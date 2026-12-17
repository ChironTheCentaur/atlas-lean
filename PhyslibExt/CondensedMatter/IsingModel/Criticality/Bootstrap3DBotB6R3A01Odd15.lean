/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A01Core

/-!
# Mixed Odd Chunk 15 for `[0.517,0.51735]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [19..23]` for `b6r3a_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_01_od19_0 :
    b6r3a_01_odBoxOk 19
      ⟨80, 81, 4, 28, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_1 :
    b6r3a_01_odBoxOk 19
      ⟨81, 82, 4, 28, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_2 :
    b6r3a_01_odBoxOk 19
      ⟨82, 83, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_3 :
    b6r3a_01_odBoxOk 19
      ⟨83, 84, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_4 :
    b6r3a_01_odBoxOk 19
      ⟨84, 85, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_5 :
    b6r3a_01_odBoxOk 19
      ⟨85, 86, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_6 :
    b6r3a_01_odBoxOk 19
      ⟨86, 87, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_7 :
    b6r3a_01_odBoxOk 19
      ⟨87, 88, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_8 :
    b6r3a_01_odBoxOk 19
      ⟨88, 89, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_9 :
    b6r3a_01_odBoxOk 19
      ⟨89, 90, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_10 :
    b6r3a_01_odBoxOk 19
      ⟨45, 46, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_11 :
    b6r3a_01_odBoxOk 19
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_12 :
    b6r3a_01_odBoxOk 19
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_13 :
    b6r3a_01_odBoxOk 19
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_14 :
    b6r3a_01_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_15 :
    b6r3a_01_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_16 :
    b6r3a_01_odBoxOk 19
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_17 :
    b6r3a_01_odBoxOk 19
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_18 :
    b6r3a_01_odBoxOk 19
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_19 :
    b6r3a_01_odBoxOk 19
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_20 :
    b6r3a_01_odBoxOk 19
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_21 :
    b6r3a_01_odBoxOk 19
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_22 :
    b6r3a_01_odBoxOk 19
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_23 :
    b6r3a_01_odBoxOk 19
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_24 :
    b6r3a_01_odBoxOk 19
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_25 :
    b6r3a_01_odBoxOk 19
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_26 :
    b6r3a_01_odBoxOk 19
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_27 :
    b6r3a_01_odBoxOk 19
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_28 :
    b6r3a_01_odBoxOk 19
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_29 :
    b6r3a_01_odBoxOk 19
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_30 :
    b6r3a_01_odBoxOk 19
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_31 :
    b6r3a_01_odBoxOk 19
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_32 :
    b6r3a_01_odBoxOk 19
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_33 :
    b6r3a_01_odBoxOk 19
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_34 :
    b6r3a_01_odBoxOk 19
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_35 :
    b6r3a_01_odBoxOk 19
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_36 :
    b6r3a_01_odBoxOk 19
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_37 :
    b6r3a_01_odBoxOk 19
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_38 :
    b6r3a_01_odBoxOk 19
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_39 :
    b6r3a_01_odBoxOk 19
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_40 :
    b6r3a_01_odBoxOk 19
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_41 :
    b6r3a_01_odBoxOk 19
      ⟨76, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_42 :
    b6r3a_01_odBoxOk 19
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_43 :
    b6r3a_01_odBoxOk 19
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_44 :
    b6r3a_01_odBoxOk 19
      ⟨79, 81, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_45 :
    b6r3a_01_odBoxOk 19
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_46 :
    b6r3a_01_odBoxOk 19
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_47 :
    b6r3a_01_odBoxOk 19
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_48 :
    b6r3a_01_odBoxOk 19
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_49 :
    b6r3a_01_odBoxOk 19
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_50 :
    b6r3a_01_odBoxOk 19
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_51 :
    b6r3a_01_odBoxOk 19
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od19_52 :
    b6r3a_01_odBoxOk 19
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_01_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_pPos b6r3a_01_pNeg b6r3a_01_pPosCol b6r3a_01_pNegCol
      10340 10347 27965 27970 20000 19
      48 1 20 1 b6r3a_01_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od19_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_01_od20_0 :
    b6r3a_01_odBoxOk 20
      ⟨84, 85, 4, 27, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_1 :
    b6r3a_01_odBoxOk 20
      ⟨85, 86, 4, 27, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_2 :
    b6r3a_01_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_3 :
    b6r3a_01_odBoxOk 20
      ⟨87, 88, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_4 :
    b6r3a_01_odBoxOk 20
      ⟨88, 89, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_5 :
    b6r3a_01_odBoxOk 20
      ⟨89, 90, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_6 :
    b6r3a_01_odBoxOk 20
      ⟨90, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_7 :
    b6r3a_01_odBoxOk 20
      ⟨91, 92, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_8 :
    b6r3a_01_odBoxOk 20
      ⟨92, 93, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_9 :
    b6r3a_01_odBoxOk 20
      ⟨93, 94, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_10 :
    b6r3a_01_odBoxOk 20
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_11 :
    b6r3a_01_odBoxOk 20
      ⟨95, 96, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_12 :
    b6r3a_01_odBoxOk 20
      ⟨96, 97, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_13 :
    b6r3a_01_odBoxOk 20
      ⟨97, 99, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_14 :
    b6r3a_01_odBoxOk 20
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_15 :
    b6r3a_01_odBoxOk 20
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_16 :
    b6r3a_01_odBoxOk 20
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_17 :
    b6r3a_01_odBoxOk 20
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_18 :
    b6r3a_01_odBoxOk 20
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_19 :
    b6r3a_01_odBoxOk 20
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_20 :
    b6r3a_01_odBoxOk 20
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_21 :
    b6r3a_01_odBoxOk 20
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_22 :
    b6r3a_01_odBoxOk 20
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_23 :
    b6r3a_01_odBoxOk 20
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_24 :
    b6r3a_01_odBoxOk 20
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_25 :
    b6r3a_01_odBoxOk 20
      ⟨121, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_26 :
    b6r3a_01_odBoxOk 20
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_27 :
    b6r3a_01_odBoxOk 20
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_28 :
    b6r3a_01_odBoxOk 20
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_29 :
    b6r3a_01_odBoxOk 20
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_30 :
    b6r3a_01_odBoxOk 20
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_31 :
    b6r3a_01_odBoxOk 20
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_32 :
    b6r3a_01_odBoxOk 20
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_33 :
    b6r3a_01_odBoxOk 20
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_34 :
    b6r3a_01_odBoxOk 20
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_35 :
    b6r3a_01_odBoxOk 20
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_36 :
    b6r3a_01_odBoxOk 20
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_37 :
    b6r3a_01_odBoxOk 20
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_38 :
    b6r3a_01_odBoxOk 20
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_39 :
    b6r3a_01_odBoxOk 20
      ⟨177, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od20_40 :
    b6r3a_01_odBoxOk 20
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_01_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_pPos b6r3a_01_pNeg b6r3a_01_pPosCol b6r3a_01_pNegCol
      10340 10347 27965 27970 20000 20
      48 1 21 1 b6r3a_01_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od20_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_01_od21_0 :
    b6r3a_01_odBoxOk 21
      ⟨88, 89, 4, 26, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_1 :
    b6r3a_01_odBoxOk 21
      ⟨89, 90, 4, 26, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_2 :
    b6r3a_01_odBoxOk 21
      ⟨90, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_3 :
    b6r3a_01_odBoxOk 21
      ⟨91, 92, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_4 :
    b6r3a_01_odBoxOk 21
      ⟨92, 93, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_5 :
    b6r3a_01_odBoxOk 21
      ⟨93, 94, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_6 :
    b6r3a_01_odBoxOk 21
      ⟨94, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_7 :
    b6r3a_01_odBoxOk 21
      ⟨95, 96, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_8 :
    b6r3a_01_odBoxOk 21
      ⟨48, 49, 2, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_9 :
    b6r3a_01_odBoxOk 21
      ⟨49, 50, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_10 :
    b6r3a_01_odBoxOk 21
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_11 :
    b6r3a_01_odBoxOk 21
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_12 :
    b6r3a_01_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_13 :
    b6r3a_01_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_14 :
    b6r3a_01_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_15 :
    b6r3a_01_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_16 :
    b6r3a_01_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_17 :
    b6r3a_01_odBoxOk 21
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_18 :
    b6r3a_01_odBoxOk 21
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_19 :
    b6r3a_01_odBoxOk 21
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_20 :
    b6r3a_01_odBoxOk 21
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_21 :
    b6r3a_01_odBoxOk 21
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_22 :
    b6r3a_01_odBoxOk 21
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_23 :
    b6r3a_01_odBoxOk 21
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_24 :
    b6r3a_01_odBoxOk 21
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_25 :
    b6r3a_01_odBoxOk 21
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_26 :
    b6r3a_01_odBoxOk 21
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_27 :
    b6r3a_01_odBoxOk 21
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_28 :
    b6r3a_01_odBoxOk 21
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_29 :
    b6r3a_01_odBoxOk 21
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_30 :
    b6r3a_01_odBoxOk 21
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_31 :
    b6r3a_01_odBoxOk 21
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_32 :
    b6r3a_01_odBoxOk 21
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_33 :
    b6r3a_01_odBoxOk 21
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_34 :
    b6r3a_01_odBoxOk 21
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_35 :
    b6r3a_01_odBoxOk 21
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_36 :
    b6r3a_01_odBoxOk 21
      ⟨76, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_37 :
    b6r3a_01_odBoxOk 21
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_38 :
    b6r3a_01_odBoxOk 21
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_39 :
    b6r3a_01_odBoxOk 21
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_40 :
    b6r3a_01_odBoxOk 21
      ⟨80, 81, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_41 :
    b6r3a_01_odBoxOk 21
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_42 :
    b6r3a_01_odBoxOk 21
      ⟨41, 42, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_43 :
    b6r3a_01_odBoxOk 21
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_44 :
    b6r3a_01_odBoxOk 21
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_45 :
    b6r3a_01_odBoxOk 21
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_46 :
    b6r3a_01_odBoxOk 21
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_47 :
    b6r3a_01_odBoxOk 21
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od21_48 :
    b6r3a_01_odBoxOk 21
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_01_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_pPos b6r3a_01_pNeg b6r3a_01_pPosCol b6r3a_01_pNegCol
      10340 10347 27965 27970 20000 21
      48 1 22 1 b6r3a_01_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od21_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_01_od22_0 :
    b6r3a_01_odBoxOk 22
      ⟨92, 93, 4, 25, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_1 :
    b6r3a_01_odBoxOk 22
      ⟨93, 94, 4, 25, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_2 :
    b6r3a_01_odBoxOk 22
      ⟨94, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_3 :
    b6r3a_01_odBoxOk 22
      ⟨95, 96, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_4 :
    b6r3a_01_odBoxOk 22
      ⟨96, 97, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_5 :
    b6r3a_01_odBoxOk 22
      ⟨97, 98, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_6 :
    b6r3a_01_odBoxOk 22
      ⟨98, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_7 :
    b6r3a_01_odBoxOk 22
      ⟨99, 100, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_8 :
    b6r3a_01_odBoxOk 22
      ⟨100, 101, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_9 :
    b6r3a_01_odBoxOk 22
      ⟨101, 102, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_10 :
    b6r3a_01_odBoxOk 22
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_11 :
    b6r3a_01_odBoxOk 22
      ⟨52, 53, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_12 :
    b6r3a_01_odBoxOk 22
      ⟨53, 54, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_13 :
    b6r3a_01_odBoxOk 22
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_14 :
    b6r3a_01_odBoxOk 22
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_15 :
    b6r3a_01_odBoxOk 22
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_16 :
    b6r3a_01_odBoxOk 22
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_17 :
    b6r3a_01_odBoxOk 22
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_18 :
    b6r3a_01_odBoxOk 22
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_19 :
    b6r3a_01_odBoxOk 22
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_20 :
    b6r3a_01_odBoxOk 22
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_21 :
    b6r3a_01_odBoxOk 22
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_22 :
    b6r3a_01_odBoxOk 22
      ⟨63, 65, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_23 :
    b6r3a_01_odBoxOk 22
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_24 :
    b6r3a_01_odBoxOk 22
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_25 :
    b6r3a_01_odBoxOk 22
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_26 :
    b6r3a_01_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_27 :
    b6r3a_01_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_28 :
    b6r3a_01_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_29 :
    b6r3a_01_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_30 :
    b6r3a_01_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_31 :
    b6r3a_01_odBoxOk 22
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_32 :
    b6r3a_01_odBoxOk 22
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_33 :
    b6r3a_01_odBoxOk 22
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_34 :
    b6r3a_01_odBoxOk 22
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_35 :
    b6r3a_01_odBoxOk 22
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od22_36 :
    b6r3a_01_odBoxOk 22
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_01_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_pPos b6r3a_01_pNeg b6r3a_01_pPosCol b6r3a_01_pNegCol
      10340 10347 27965 27970 20000 22
      48 1 23 1 b6r3a_01_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od22_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r3a_01_od23_0 :
    b6r3a_01_odBoxOk 23
      ⟨96, 97, 4, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_1 :
    b6r3a_01_odBoxOk 23
      ⟨97, 98, 4, 24, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_2 :
    b6r3a_01_odBoxOk 23
      ⟨98, 99, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_3 :
    b6r3a_01_odBoxOk 23
      ⟨99, 100, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_4 :
    b6r3a_01_odBoxOk 23
      ⟨100, 101, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_5 :
    b6r3a_01_odBoxOk 23
      ⟨101, 102, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_6 :
    b6r3a_01_odBoxOk 23
      ⟨102, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_7 :
    b6r3a_01_odBoxOk 23
      ⟨103, 105, 4, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_8 :
    b6r3a_01_odBoxOk 23
      ⟨105, 107, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_9 :
    b6r3a_01_odBoxOk 23
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_10 :
    b6r3a_01_odBoxOk 23
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_11 :
    b6r3a_01_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_12 :
    b6r3a_01_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_13 :
    b6r3a_01_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_14 :
    b6r3a_01_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_15 :
    b6r3a_01_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_16 :
    b6r3a_01_odBoxOk 23
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_17 :
    b6r3a_01_odBoxOk 23
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_18 :
    b6r3a_01_odBoxOk 23
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_19 :
    b6r3a_01_odBoxOk 23
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_20 :
    b6r3a_01_odBoxOk 23
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_21 :
    b6r3a_01_odBoxOk 23
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_22 :
    b6r3a_01_odBoxOk 23
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_23 :
    b6r3a_01_odBoxOk 23
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_24 :
    b6r3a_01_odBoxOk 23
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_25 :
    b6r3a_01_odBoxOk 23
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_26 :
    b6r3a_01_odBoxOk 23
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_27 :
    b6r3a_01_odBoxOk 23
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_28 :
    b6r3a_01_odBoxOk 23
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_29 :
    b6r3a_01_odBoxOk 23
      ⟨147, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_30 :
    b6r3a_01_odBoxOk 23
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_31 :
    b6r3a_01_odBoxOk 23
      ⟨151, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_32 :
    b6r3a_01_odBoxOk 23
      ⟨153, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_33 :
    b6r3a_01_odBoxOk 23
      ⟨155, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_34 :
    b6r3a_01_odBoxOk 23
      ⟨157, 159, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_35 :
    b6r3a_01_odBoxOk 23
      ⟨159, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_36 :
    b6r3a_01_odBoxOk 23
      ⟨161, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_37 :
    b6r3a_01_odBoxOk 23
      ⟨163, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_38 :
    b6r3a_01_odBoxOk 23
      ⟨165, 167, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_39 :
    b6r3a_01_odBoxOk 23
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_40 :
    b6r3a_01_odBoxOk 23
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_41 :
    b6r3a_01_odBoxOk 23
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_42 :
    b6r3a_01_odBoxOk 23
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_43 :
    b6r3a_01_odBoxOk 23
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_44 :
    b6r3a_01_odBoxOk 23
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_01_od23_45 :
    b6r3a_01_odBoxOk 23
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r3a_01_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_pPos b6r3a_01_pNeg b6r3a_01_pPosCol b6r3a_01_pNegCol
      10340 10347 27965 27970 20000 23
      48 1 24 1 b6r3a_01_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_od23_45 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
