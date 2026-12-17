/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Mixed Odd Chunk 12 for `[0.517,0.517044]x[1.397375,1.397438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..24]` for `b6r1_01aababaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_01aababaa_od17_0 :
    b6r1_01aababaa_odBoxOk 17
      ⟨72, 73, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_1 :
    b6r1_01aababaa_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_2 :
    b6r1_01aababaa_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_3 :
    b6r1_01aababaa_odBoxOk 17
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_4 :
    b6r1_01aababaa_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_5 :
    b6r1_01aababaa_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_6 :
    b6r1_01aababaa_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_7 :
    b6r1_01aababaa_odBoxOk 17
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_8 :
    b6r1_01aababaa_odBoxOk 17
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_9 :
    b6r1_01aababaa_odBoxOk 17
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_10 :
    b6r1_01aababaa_odBoxOk 17
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_11 :
    b6r1_01aababaa_odBoxOk 17
      ⟨83, 84, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_12 :
    b6r1_01aababaa_odBoxOk 17
      ⟨42, 43, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_13 :
    b6r1_01aababaa_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_14 :
    b6r1_01aababaa_odBoxOk 17
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_15 :
    b6r1_01aababaa_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_16 :
    b6r1_01aababaa_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_17 :
    b6r1_01aababaa_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_18 :
    b6r1_01aababaa_odBoxOk 17
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_19 :
    b6r1_01aababaa_odBoxOk 17
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_20 :
    b6r1_01aababaa_odBoxOk 17
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_21 :
    b6r1_01aababaa_odBoxOk 17
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_22 :
    b6r1_01aababaa_odBoxOk 17
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_23 :
    b6r1_01aababaa_odBoxOk 17
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_24 :
    b6r1_01aababaa_odBoxOk 17
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_25 :
    b6r1_01aababaa_odBoxOk 17
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_26 :
    b6r1_01aababaa_odBoxOk 17
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_27 :
    b6r1_01aababaa_odBoxOk 17
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_28 :
    b6r1_01aababaa_odBoxOk 17
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_29 :
    b6r1_01aababaa_odBoxOk 17
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_30 :
    b6r1_01aababaa_odBoxOk 17
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_31 :
    b6r1_01aababaa_odBoxOk 17
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_32 :
    b6r1_01aababaa_odBoxOk 17
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_33 :
    b6r1_01aababaa_odBoxOk 17
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_34 :
    b6r1_01aababaa_odBoxOk 17
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_35 :
    b6r1_01aababaa_odBoxOk 17
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_36 :
    b6r1_01aababaa_odBoxOk 17
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_37 :
    b6r1_01aababaa_odBoxOk 17
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_38 :
    b6r1_01aababaa_odBoxOk 17
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_39 :
    b6r1_01aababaa_odBoxOk 17
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_40 :
    b6r1_01aababaa_odBoxOk 17
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_41 :
    b6r1_01aababaa_odBoxOk 17
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_42 :
    b6r1_01aababaa_odBoxOk 17
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_43 :
    b6r1_01aababaa_odBoxOk 17
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_44 :
    b6r1_01aababaa_odBoxOk 17
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_45 :
    b6r1_01aababaa_odBoxOk 17
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_46 :
    b6r1_01aababaa_odBoxOk 17
      ⟨38, 39, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_47 :
    b6r1_01aababaa_odBoxOk 17
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_48 :
    b6r1_01aababaa_odBoxOk 17
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_49 :
    b6r1_01aababaa_odBoxOk 17
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_50 :
    b6r1_01aababaa_odBoxOk 17
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_51 :
    b6r1_01aababaa_odBoxOk 17
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_52 :
    b6r1_01aababaa_odBoxOk 17
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_53 :
    b6r1_01aababaa_odBoxOk 17
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_54 :
    b6r1_01aababaa_odBoxOk 17
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od17_55 :
    b6r1_01aababaa_odBoxOk 17
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 17
      48 1 18 1 b6r1_01aababaa_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od17_55 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od18_0 :
    b6r1_01aababaa_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_1 :
    b6r1_01aababaa_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_2 :
    b6r1_01aababaa_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_3 :
    b6r1_01aababaa_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_4 :
    b6r1_01aababaa_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_5 :
    b6r1_01aababaa_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_6 :
    b6r1_01aababaa_odBoxOk 18
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_7 :
    b6r1_01aababaa_odBoxOk 18
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_8 :
    b6r1_01aababaa_odBoxOk 18
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_9 :
    b6r1_01aababaa_odBoxOk 18
      ⟨85, 86, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_10 :
    b6r1_01aababaa_odBoxOk 18
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_11 :
    b6r1_01aababaa_odBoxOk 18
      ⟨87, 88, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_12 :
    b6r1_01aababaa_odBoxOk 18
      ⟨44, 45, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_13 :
    b6r1_01aababaa_odBoxOk 18
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_14 :
    b6r1_01aababaa_odBoxOk 18
      ⟨46, 47, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_15 :
    b6r1_01aababaa_odBoxOk 18
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_16 :
    b6r1_01aababaa_odBoxOk 18
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_17 :
    b6r1_01aababaa_odBoxOk 18
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_18 :
    b6r1_01aababaa_odBoxOk 18
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_19 :
    b6r1_01aababaa_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_20 :
    b6r1_01aababaa_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_21 :
    b6r1_01aababaa_odBoxOk 18
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_22 :
    b6r1_01aababaa_odBoxOk 18
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_23 :
    b6r1_01aababaa_odBoxOk 18
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_24 :
    b6r1_01aababaa_odBoxOk 18
      ⟨28, 29, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_25 :
    b6r1_01aababaa_odBoxOk 18
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_26 :
    b6r1_01aababaa_odBoxOk 18
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_27 :
    b6r1_01aababaa_odBoxOk 18
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_28 :
    b6r1_01aababaa_odBoxOk 18
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_29 :
    b6r1_01aababaa_odBoxOk 18
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_30 :
    b6r1_01aababaa_odBoxOk 18
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_31 :
    b6r1_01aababaa_odBoxOk 18
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_32 :
    b6r1_01aababaa_odBoxOk 18
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_33 :
    b6r1_01aababaa_odBoxOk 18
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_34 :
    b6r1_01aababaa_odBoxOk 18
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_35 :
    b6r1_01aababaa_odBoxOk 18
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_36 :
    b6r1_01aababaa_odBoxOk 18
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_37 :
    b6r1_01aababaa_odBoxOk 18
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_38 :
    b6r1_01aababaa_odBoxOk 18
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_39 :
    b6r1_01aababaa_odBoxOk 18
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od18_40 :
    b6r1_01aababaa_odBoxOk 18
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 18
      48 1 19 1 b6r1_01aababaa_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od18_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od19_0 :
    b6r1_01aababaa_odBoxOk 19
      ⟨80, 81, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_1 :
    b6r1_01aababaa_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_2 :
    b6r1_01aababaa_odBoxOk 19
      ⟨82, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_3 :
    b6r1_01aababaa_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_4 :
    b6r1_01aababaa_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_5 :
    b6r1_01aababaa_odBoxOk 19
      ⟨85, 86, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_6 :
    b6r1_01aababaa_odBoxOk 19
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_7 :
    b6r1_01aababaa_odBoxOk 19
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_8 :
    b6r1_01aababaa_odBoxOk 19
      ⟨88, 89, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_9 :
    b6r1_01aababaa_odBoxOk 19
      ⟨89, 91, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_10 :
    b6r1_01aababaa_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_11 :
    b6r1_01aababaa_odBoxOk 19
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_12 :
    b6r1_01aababaa_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_13 :
    b6r1_01aababaa_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_14 :
    b6r1_01aababaa_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_15 :
    b6r1_01aababaa_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_16 :
    b6r1_01aababaa_odBoxOk 19
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_17 :
    b6r1_01aababaa_odBoxOk 19
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_18 :
    b6r1_01aababaa_odBoxOk 19
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_19 :
    b6r1_01aababaa_odBoxOk 19
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_20 :
    b6r1_01aababaa_odBoxOk 19
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_21 :
    b6r1_01aababaa_odBoxOk 19
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_22 :
    b6r1_01aababaa_odBoxOk 19
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_23 :
    b6r1_01aababaa_odBoxOk 19
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_24 :
    b6r1_01aababaa_odBoxOk 19
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_25 :
    b6r1_01aababaa_odBoxOk 19
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_26 :
    b6r1_01aababaa_odBoxOk 19
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_27 :
    b6r1_01aababaa_odBoxOk 19
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_28 :
    b6r1_01aababaa_odBoxOk 19
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_29 :
    b6r1_01aababaa_odBoxOk 19
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_30 :
    b6r1_01aababaa_odBoxOk 19
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_31 :
    b6r1_01aababaa_odBoxOk 19
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_32 :
    b6r1_01aababaa_odBoxOk 19
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_33 :
    b6r1_01aababaa_odBoxOk 19
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_34 :
    b6r1_01aababaa_odBoxOk 19
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_35 :
    b6r1_01aababaa_odBoxOk 19
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_36 :
    b6r1_01aababaa_odBoxOk 19
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_37 :
    b6r1_01aababaa_odBoxOk 19
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_38 :
    b6r1_01aababaa_odBoxOk 19
      ⟨147, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_39 :
    b6r1_01aababaa_odBoxOk 19
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_40 :
    b6r1_01aababaa_odBoxOk 19
      ⟨151, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_41 :
    b6r1_01aababaa_odBoxOk 19
      ⟨153, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_42 :
    b6r1_01aababaa_odBoxOk 19
      ⟨155, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_43 :
    b6r1_01aababaa_odBoxOk 19
      ⟨157, 159, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_44 :
    b6r1_01aababaa_odBoxOk 19
      ⟨159, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_45 :
    b6r1_01aababaa_odBoxOk 19
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_46 :
    b6r1_01aababaa_odBoxOk 19
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_47 :
    b6r1_01aababaa_odBoxOk 19
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_48 :
    b6r1_01aababaa_odBoxOk 19
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_49 :
    b6r1_01aababaa_odBoxOk 19
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_50 :
    b6r1_01aababaa_odBoxOk 19
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_51 :
    b6r1_01aababaa_odBoxOk 19
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od19_52 :
    b6r1_01aababaa_odBoxOk 19
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 19
      48 1 20 1 b6r1_01aababaa_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od19_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od20_0 :
    b6r1_01aababaa_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_1 :
    b6r1_01aababaa_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_2 :
    b6r1_01aababaa_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_3 :
    b6r1_01aababaa_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_4 :
    b6r1_01aababaa_odBoxOk 20
      ⟨88, 89, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_5 :
    b6r1_01aababaa_odBoxOk 20
      ⟨89, 90, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_6 :
    b6r1_01aababaa_odBoxOk 20
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_7 :
    b6r1_01aababaa_odBoxOk 20
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_8 :
    b6r1_01aababaa_odBoxOk 20
      ⟨46, 47, 2, 25, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_9 :
    b6r1_01aababaa_odBoxOk 20
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_10 :
    b6r1_01aababaa_odBoxOk 20
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_11 :
    b6r1_01aababaa_odBoxOk 20
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_12 :
    b6r1_01aababaa_odBoxOk 20
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_13 :
    b6r1_01aababaa_odBoxOk 20
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_14 :
    b6r1_01aababaa_odBoxOk 20
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_15 :
    b6r1_01aababaa_odBoxOk 20
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_16 :
    b6r1_01aababaa_odBoxOk 20
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_17 :
    b6r1_01aababaa_odBoxOk 20
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_18 :
    b6r1_01aababaa_odBoxOk 20
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_19 :
    b6r1_01aababaa_odBoxOk 20
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_20 :
    b6r1_01aababaa_odBoxOk 20
      ⟨29, 30, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_21 :
    b6r1_01aababaa_odBoxOk 20
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_22 :
    b6r1_01aababaa_odBoxOk 20
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_23 :
    b6r1_01aababaa_odBoxOk 20
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_24 :
    b6r1_01aababaa_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_25 :
    b6r1_01aababaa_odBoxOk 20
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_26 :
    b6r1_01aababaa_odBoxOk 20
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_27 :
    b6r1_01aababaa_odBoxOk 20
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_28 :
    b6r1_01aababaa_odBoxOk 20
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_29 :
    b6r1_01aababaa_odBoxOk 20
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_30 :
    b6r1_01aababaa_odBoxOk 20
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_31 :
    b6r1_01aababaa_odBoxOk 20
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_32 :
    b6r1_01aababaa_odBoxOk 20
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_33 :
    b6r1_01aababaa_odBoxOk 20
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_34 :
    b6r1_01aababaa_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od20_35 :
    b6r1_01aababaa_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 20
      48 1 21 1 b6r1_01aababaa_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od20_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od21_0 :
    b6r1_01aababaa_odBoxOk 21
      ⟨88, 89, 4, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_1 :
    b6r1_01aababaa_odBoxOk 21
      ⟨89, 90, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_2 :
    b6r1_01aababaa_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_3 :
    b6r1_01aababaa_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_4 :
    b6r1_01aababaa_odBoxOk 21
      ⟨92, 93, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_5 :
    b6r1_01aababaa_odBoxOk 21
      ⟨93, 94, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_6 :
    b6r1_01aababaa_odBoxOk 21
      ⟨47, 48, 2, 25, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_7 :
    b6r1_01aababaa_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_8 :
    b6r1_01aababaa_odBoxOk 21
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_9 :
    b6r1_01aababaa_odBoxOk 21
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_10 :
    b6r1_01aababaa_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_11 :
    b6r1_01aababaa_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_12 :
    b6r1_01aababaa_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_13 :
    b6r1_01aababaa_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_14 :
    b6r1_01aababaa_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_15 :
    b6r1_01aababaa_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_16 :
    b6r1_01aababaa_odBoxOk 21
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_17 :
    b6r1_01aababaa_odBoxOk 21
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_18 :
    b6r1_01aababaa_odBoxOk 21
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_19 :
    b6r1_01aababaa_odBoxOk 21
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_20 :
    b6r1_01aababaa_odBoxOk 21
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_21 :
    b6r1_01aababaa_odBoxOk 21
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_22 :
    b6r1_01aababaa_odBoxOk 21
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_23 :
    b6r1_01aababaa_odBoxOk 21
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_24 :
    b6r1_01aababaa_odBoxOk 21
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_25 :
    b6r1_01aababaa_odBoxOk 21
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_26 :
    b6r1_01aababaa_odBoxOk 21
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_27 :
    b6r1_01aababaa_odBoxOk 21
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_28 :
    b6r1_01aababaa_odBoxOk 21
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_29 :
    b6r1_01aababaa_odBoxOk 21
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_30 :
    b6r1_01aababaa_odBoxOk 21
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_31 :
    b6r1_01aababaa_odBoxOk 21
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_32 :
    b6r1_01aababaa_odBoxOk 21
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_33 :
    b6r1_01aababaa_odBoxOk 21
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_34 :
    b6r1_01aababaa_odBoxOk 21
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_35 :
    b6r1_01aababaa_odBoxOk 21
      ⟨76, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_36 :
    b6r1_01aababaa_odBoxOk 21
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_37 :
    b6r1_01aababaa_odBoxOk 21
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_38 :
    b6r1_01aababaa_odBoxOk 21
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_39 :
    b6r1_01aababaa_odBoxOk 21
      ⟨80, 81, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_40 :
    b6r1_01aababaa_odBoxOk 21
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_41 :
    b6r1_01aababaa_odBoxOk 21
      ⟨82, 83, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_42 :
    b6r1_01aababaa_odBoxOk 21
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_43 :
    b6r1_01aababaa_odBoxOk 21
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_44 :
    b6r1_01aababaa_odBoxOk 21
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_45 :
    b6r1_01aababaa_odBoxOk 21
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_46 :
    b6r1_01aababaa_odBoxOk 21
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_47 :
    b6r1_01aababaa_odBoxOk 21
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od21_48 :
    b6r1_01aababaa_odBoxOk 21
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 21
      48 1 22 1 b6r1_01aababaa_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od21_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od22_0 :
    b6r1_01aababaa_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_1 :
    b6r1_01aababaa_odBoxOk 22
      ⟨93, 94, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_2 :
    b6r1_01aababaa_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_3 :
    b6r1_01aababaa_odBoxOk 22
      ⟨95, 96, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_4 :
    b6r1_01aababaa_odBoxOk 22
      ⟨96, 97, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_5 :
    b6r1_01aababaa_odBoxOk 22
      ⟨97, 99, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_6 :
    b6r1_01aababaa_odBoxOk 22
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_7 :
    b6r1_01aababaa_odBoxOk 22
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_8 :
    b6r1_01aababaa_odBoxOk 22
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_9 :
    b6r1_01aababaa_odBoxOk 22
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_10 :
    b6r1_01aababaa_odBoxOk 22
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_11 :
    b6r1_01aababaa_odBoxOk 22
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_12 :
    b6r1_01aababaa_odBoxOk 22
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_13 :
    b6r1_01aababaa_odBoxOk 22
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_14 :
    b6r1_01aababaa_odBoxOk 22
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_15 :
    b6r1_01aababaa_odBoxOk 22
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_16 :
    b6r1_01aababaa_odBoxOk 22
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_17 :
    b6r1_01aababaa_odBoxOk 22
      ⟨121, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_18 :
    b6r1_01aababaa_odBoxOk 22
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_19 :
    b6r1_01aababaa_odBoxOk 22
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_20 :
    b6r1_01aababaa_odBoxOk 22
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_21 :
    b6r1_01aababaa_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_22 :
    b6r1_01aababaa_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_23 :
    b6r1_01aababaa_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_24 :
    b6r1_01aababaa_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_25 :
    b6r1_01aababaa_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_26 :
    b6r1_01aababaa_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_27 :
    b6r1_01aababaa_odBoxOk 22
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_28 :
    b6r1_01aababaa_odBoxOk 22
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_29 :
    b6r1_01aababaa_odBoxOk 22
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_30 :
    b6r1_01aababaa_odBoxOk 22
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od22_31 :
    b6r1_01aababaa_odBoxOk 22
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 22
      48 1 23 1 b6r1_01aababaa_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od22_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od23_0 :
    b6r1_01aababaa_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_1 :
    b6r1_01aababaa_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_2 :
    b6r1_01aababaa_odBoxOk 23
      ⟨99, 100, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_3 :
    b6r1_01aababaa_odBoxOk 23
      ⟨50, 51, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_4 :
    b6r1_01aababaa_odBoxOk 23
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_5 :
    b6r1_01aababaa_odBoxOk 23
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_6 :
    b6r1_01aababaa_odBoxOk 23
      ⟨53, 54, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_7 :
    b6r1_01aababaa_odBoxOk 23
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_8 :
    b6r1_01aababaa_odBoxOk 23
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_9 :
    b6r1_01aababaa_odBoxOk 23
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_10 :
    b6r1_01aababaa_odBoxOk 23
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_11 :
    b6r1_01aababaa_odBoxOk 23
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_12 :
    b6r1_01aababaa_odBoxOk 23
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_13 :
    b6r1_01aababaa_odBoxOk 23
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_14 :
    b6r1_01aababaa_odBoxOk 23
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_15 :
    b6r1_01aababaa_odBoxOk 23
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_16 :
    b6r1_01aababaa_odBoxOk 23
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_17 :
    b6r1_01aababaa_odBoxOk 23
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_18 :
    b6r1_01aababaa_odBoxOk 23
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_19 :
    b6r1_01aababaa_odBoxOk 23
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_20 :
    b6r1_01aababaa_odBoxOk 23
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_21 :
    b6r1_01aababaa_odBoxOk 23
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_22 :
    b6r1_01aababaa_odBoxOk 23
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_23 :
    b6r1_01aababaa_odBoxOk 23
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_24 :
    b6r1_01aababaa_odBoxOk 23
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_25 :
    b6r1_01aababaa_odBoxOk 23
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_26 :
    b6r1_01aababaa_odBoxOk 23
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_27 :
    b6r1_01aababaa_odBoxOk 23
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_28 :
    b6r1_01aababaa_odBoxOk 23
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_29 :
    b6r1_01aababaa_odBoxOk 23
      ⟨76, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_30 :
    b6r1_01aababaa_odBoxOk 23
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_31 :
    b6r1_01aababaa_odBoxOk 23
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_32 :
    b6r1_01aababaa_odBoxOk 23
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_33 :
    b6r1_01aababaa_odBoxOk 23
      ⟨80, 81, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_34 :
    b6r1_01aababaa_odBoxOk 23
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_35 :
    b6r1_01aababaa_odBoxOk 23
      ⟨82, 83, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_36 :
    b6r1_01aababaa_odBoxOk 23
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_37 :
    b6r1_01aababaa_odBoxOk 23
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_38 :
    b6r1_01aababaa_odBoxOk 23
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_39 :
    b6r1_01aababaa_odBoxOk 23
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_40 :
    b6r1_01aababaa_odBoxOk 23
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_41 :
    b6r1_01aababaa_odBoxOk 23
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_42 :
    b6r1_01aababaa_odBoxOk 23
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od23_43 :
    b6r1_01aababaa_odBoxOk 23
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 23
      48 1 24 1 b6r1_01aababaa_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od23_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od24_0 :
    b6r1_01aababaa_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_1 :
    b6r1_01aababaa_odBoxOk 24
      ⟨101, 102, 4, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_2 :
    b6r1_01aababaa_odBoxOk 24
      ⟨102, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_3 :
    b6r1_01aababaa_odBoxOk 24
      ⟨103, 105, 4, 23, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_4 :
    b6r1_01aababaa_odBoxOk 24
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_5 :
    b6r1_01aababaa_odBoxOk 24
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_6 :
    b6r1_01aababaa_odBoxOk 24
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_7 :
    b6r1_01aababaa_odBoxOk 24
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_8 :
    b6r1_01aababaa_odBoxOk 24
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_9 :
    b6r1_01aababaa_odBoxOk 24
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_10 :
    b6r1_01aababaa_odBoxOk 24
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_11 :
    b6r1_01aababaa_odBoxOk 24
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_12 :
    b6r1_01aababaa_odBoxOk 24
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_13 :
    b6r1_01aababaa_odBoxOk 24
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_14 :
    b6r1_01aababaa_odBoxOk 24
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_15 :
    b6r1_01aababaa_odBoxOk 24
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_16 :
    b6r1_01aababaa_odBoxOk 24
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_17 :
    b6r1_01aababaa_odBoxOk 24
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_18 :
    b6r1_01aababaa_odBoxOk 24
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_19 :
    b6r1_01aababaa_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_20 :
    b6r1_01aababaa_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_21 :
    b6r1_01aababaa_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_22 :
    b6r1_01aababaa_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_23 :
    b6r1_01aababaa_odBoxOk 24
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_24 :
    b6r1_01aababaa_odBoxOk 24
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_25 :
    b6r1_01aababaa_odBoxOk 24
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_26 :
    b6r1_01aababaa_odBoxOk 24
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_27 :
    b6r1_01aababaa_odBoxOk 24
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od24_28 :
    b6r1_01aababaa_odBoxOk 24
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 24
      48 1 25 1 b6r1_01aababaa_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od24_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
