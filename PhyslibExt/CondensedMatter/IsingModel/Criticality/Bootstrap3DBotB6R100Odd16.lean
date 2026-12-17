/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R100Core

/-!
# Mixed Odd Chunk 16 for `[0.517,0.5177]x[1.3965,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [21..24]` for `b6r1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_00_od21_0 :
    b6r1_00_odBoxOk 21
      ⟨88, 89, 4, 26, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_1 :
    b6r1_00_odBoxOk 21
      ⟨89, 90, 4, 26, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_2 :
    b6r1_00_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_3 :
    b6r1_00_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_4 :
    b6r1_00_odBoxOk 21
      ⟨92, 93, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_5 :
    b6r1_00_odBoxOk 21
      ⟨93, 94, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_6 :
    b6r1_00_odBoxOk 21
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_7 :
    b6r1_00_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_8 :
    b6r1_00_odBoxOk 21
      ⟨49, 50, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_9 :
    b6r1_00_odBoxOk 21
      ⟨50, 51, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_10 :
    b6r1_00_odBoxOk 21
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_11 :
    b6r1_00_odBoxOk 21
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_12 :
    b6r1_00_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_13 :
    b6r1_00_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_14 :
    b6r1_00_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_15 :
    b6r1_00_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_16 :
    b6r1_00_odBoxOk 21
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_17 :
    b6r1_00_odBoxOk 21
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_18 :
    b6r1_00_odBoxOk 21
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_19 :
    b6r1_00_odBoxOk 21
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_20 :
    b6r1_00_odBoxOk 21
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_21 :
    b6r1_00_odBoxOk 21
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_22 :
    b6r1_00_odBoxOk 21
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_23 :
    b6r1_00_odBoxOk 21
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_24 :
    b6r1_00_odBoxOk 21
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_25 :
    b6r1_00_odBoxOk 21
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_26 :
    b6r1_00_odBoxOk 21
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_27 :
    b6r1_00_odBoxOk 21
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_28 :
    b6r1_00_odBoxOk 21
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_29 :
    b6r1_00_odBoxOk 21
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_30 :
    b6r1_00_odBoxOk 21
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_31 :
    b6r1_00_odBoxOk 21
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_32 :
    b6r1_00_odBoxOk 21
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_33 :
    b6r1_00_odBoxOk 21
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_34 :
    b6r1_00_odBoxOk 21
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_35 :
    b6r1_00_odBoxOk 21
      ⟨76, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_36 :
    b6r1_00_odBoxOk 21
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_37 :
    b6r1_00_odBoxOk 21
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_38 :
    b6r1_00_odBoxOk 21
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_39 :
    b6r1_00_odBoxOk 21
      ⟨80, 81, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_40 :
    b6r1_00_odBoxOk 21
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_41 :
    b6r1_00_odBoxOk 21
      ⟨82, 83, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_42 :
    b6r1_00_odBoxOk 21
      ⟨83, 85, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_43 :
    b6r1_00_odBoxOk 21
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_44 :
    b6r1_00_odBoxOk 21
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_45 :
    b6r1_00_odBoxOk 21
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_46 :
    b6r1_00_odBoxOk 21
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_47 :
    b6r1_00_odBoxOk 21
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od21_48 :
    b6r1_00_odBoxOk 21
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 21
      48 1 22 1 b6r1_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od21_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_00_od22_0 :
    b6r1_00_odBoxOk 22
      ⟨92, 93, 4, 25, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_1 :
    b6r1_00_odBoxOk 22
      ⟨93, 94, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_2 :
    b6r1_00_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_3 :
    b6r1_00_odBoxOk 22
      ⟨95, 96, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_4 :
    b6r1_00_odBoxOk 22
      ⟨96, 97, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_5 :
    b6r1_00_odBoxOk 22
      ⟨97, 99, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_6 :
    b6r1_00_odBoxOk 22
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_7 :
    b6r1_00_odBoxOk 22
      ⟨101, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_8 :
    b6r1_00_odBoxOk 22
      ⟨103, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_9 :
    b6r1_00_odBoxOk 22
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_10 :
    b6r1_00_odBoxOk 22
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_11 :
    b6r1_00_odBoxOk 22
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_12 :
    b6r1_00_odBoxOk 22
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_13 :
    b6r1_00_odBoxOk 22
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_14 :
    b6r1_00_odBoxOk 22
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_15 :
    b6r1_00_odBoxOk 22
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_16 :
    b6r1_00_odBoxOk 22
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_17 :
    b6r1_00_odBoxOk 22
      ⟨121, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_18 :
    b6r1_00_odBoxOk 22
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_19 :
    b6r1_00_odBoxOk 22
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_20 :
    b6r1_00_odBoxOk 22
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_21 :
    b6r1_00_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_22 :
    b6r1_00_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_23 :
    b6r1_00_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_24 :
    b6r1_00_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_25 :
    b6r1_00_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_26 :
    b6r1_00_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_27 :
    b6r1_00_odBoxOk 22
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_28 :
    b6r1_00_odBoxOk 22
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_29 :
    b6r1_00_odBoxOk 22
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_30 :
    b6r1_00_odBoxOk 22
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od22_31 :
    b6r1_00_odBoxOk 22
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 22
      48 1 23 1 b6r1_00_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od22_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_00_od23_0 :
    b6r1_00_odBoxOk 23
      ⟨48, 49, 2, 24, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_1 :
    b6r1_00_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_2 :
    b6r1_00_odBoxOk 23
      ⟨99, 100, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_3 :
    b6r1_00_odBoxOk 23
      ⟨50, 51, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_4 :
    b6r1_00_odBoxOk 23
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_5 :
    b6r1_00_odBoxOk 23
      ⟨52, 53, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_6 :
    b6r1_00_odBoxOk 23
      ⟨53, 54, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_7 :
    b6r1_00_odBoxOk 23
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_8 :
    b6r1_00_odBoxOk 23
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_9 :
    b6r1_00_odBoxOk 23
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_10 :
    b6r1_00_odBoxOk 23
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_11 :
    b6r1_00_odBoxOk 23
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_12 :
    b6r1_00_odBoxOk 23
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_13 :
    b6r1_00_odBoxOk 23
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_14 :
    b6r1_00_odBoxOk 23
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_15 :
    b6r1_00_odBoxOk 23
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_16 :
    b6r1_00_odBoxOk 23
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_17 :
    b6r1_00_odBoxOk 23
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_18 :
    b6r1_00_odBoxOk 23
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_19 :
    b6r1_00_odBoxOk 23
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_20 :
    b6r1_00_odBoxOk 23
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_21 :
    b6r1_00_odBoxOk 23
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_22 :
    b6r1_00_odBoxOk 23
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_23 :
    b6r1_00_odBoxOk 23
      ⟨70, 71, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_24 :
    b6r1_00_odBoxOk 23
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_25 :
    b6r1_00_odBoxOk 23
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_26 :
    b6r1_00_odBoxOk 23
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_27 :
    b6r1_00_odBoxOk 23
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_28 :
    b6r1_00_odBoxOk 23
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_29 :
    b6r1_00_odBoxOk 23
      ⟨76, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_30 :
    b6r1_00_odBoxOk 23
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_31 :
    b6r1_00_odBoxOk 23
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_32 :
    b6r1_00_odBoxOk 23
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_33 :
    b6r1_00_odBoxOk 23
      ⟨80, 81, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_34 :
    b6r1_00_odBoxOk 23
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_35 :
    b6r1_00_odBoxOk 23
      ⟨82, 83, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_36 :
    b6r1_00_odBoxOk 23
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_37 :
    b6r1_00_odBoxOk 23
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_38 :
    b6r1_00_odBoxOk 23
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_39 :
    b6r1_00_odBoxOk 23
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_40 :
    b6r1_00_odBoxOk 23
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_41 :
    b6r1_00_odBoxOk 23
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_42 :
    b6r1_00_odBoxOk 23
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od23_43 :
    b6r1_00_odBoxOk 23
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 23
      48 1 24 1 b6r1_00_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od23_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_00_od24_0 :
    b6r1_00_odBoxOk 24
      ⟨100, 101, 4, 23, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_1 :
    b6r1_00_odBoxOk 24
      ⟨101, 102, 4, 23, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_2 :
    b6r1_00_odBoxOk 24
      ⟨102, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_3 :
    b6r1_00_odBoxOk 24
      ⟨103, 105, 4, 23, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_4 :
    b6r1_00_odBoxOk 24
      ⟨105, 107, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_5 :
    b6r1_00_odBoxOk 24
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_6 :
    b6r1_00_odBoxOk 24
      ⟨109, 111, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_7 :
    b6r1_00_odBoxOk 24
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_8 :
    b6r1_00_odBoxOk 24
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_9 :
    b6r1_00_odBoxOk 24
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_10 :
    b6r1_00_odBoxOk 24
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_11 :
    b6r1_00_odBoxOk 24
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_12 :
    b6r1_00_odBoxOk 24
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_13 :
    b6r1_00_odBoxOk 24
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_14 :
    b6r1_00_odBoxOk 24
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_15 :
    b6r1_00_odBoxOk 24
      ⟨127, 131, 4, 17, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_16 :
    b6r1_00_odBoxOk 24
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_17 :
    b6r1_00_odBoxOk 24
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_18 :
    b6r1_00_odBoxOk 24
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_19 :
    b6r1_00_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_20 :
    b6r1_00_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_21 :
    b6r1_00_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_22 :
    b6r1_00_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_23 :
    b6r1_00_odBoxOk 24
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_24 :
    b6r1_00_odBoxOk 24
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_25 :
    b6r1_00_odBoxOk 24
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_26 :
    b6r1_00_odBoxOk 24
      ⟨171, 179, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_27 :
    b6r1_00_odBoxOk 24
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od24_28 :
    b6r1_00_odBoxOk 24
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 24
      48 1 25 1 b6r1_00_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od24_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
