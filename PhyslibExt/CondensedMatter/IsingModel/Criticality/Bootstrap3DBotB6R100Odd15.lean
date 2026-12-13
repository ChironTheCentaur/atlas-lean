/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R100Core

/-!
# Mixed Odd Chunk 15 for `[0.517,0.5177]x[1.3965,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [18..20]` for `b6r1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_00_od18_0 :
    b6r1_00_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_1 :
    b6r1_00_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_2 :
    b6r1_00_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_3 :
    b6r1_00_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_4 :
    b6r1_00_odBoxOk 18
      ⟨80, 81, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_5 :
    b6r1_00_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_6 :
    b6r1_00_odBoxOk 18
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_7 :
    b6r1_00_odBoxOk 18
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_8 :
    b6r1_00_odBoxOk 18
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_9 :
    b6r1_00_odBoxOk 18
      ⟨85, 86, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_10 :
    b6r1_00_odBoxOk 18
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_11 :
    b6r1_00_odBoxOk 18
      ⟨87, 88, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_12 :
    b6r1_00_odBoxOk 18
      ⟨44, 45, 2, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_13 :
    b6r1_00_odBoxOk 18
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_14 :
    b6r1_00_odBoxOk 18
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_15 :
    b6r1_00_odBoxOk 18
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_16 :
    b6r1_00_odBoxOk 18
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_17 :
    b6r1_00_odBoxOk 18
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_18 :
    b6r1_00_odBoxOk 18
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_19 :
    b6r1_00_odBoxOk 18
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_20 :
    b6r1_00_odBoxOk 18
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_21 :
    b6r1_00_odBoxOk 18
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_22 :
    b6r1_00_odBoxOk 18
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_23 :
    b6r1_00_odBoxOk 18
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_24 :
    b6r1_00_odBoxOk 18
      ⟨28, 29, 1, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_25 :
    b6r1_00_odBoxOk 18
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_26 :
    b6r1_00_odBoxOk 18
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_27 :
    b6r1_00_odBoxOk 18
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_28 :
    b6r1_00_odBoxOk 18
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_29 :
    b6r1_00_odBoxOk 18
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_30 :
    b6r1_00_odBoxOk 18
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_31 :
    b6r1_00_odBoxOk 18
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_32 :
    b6r1_00_odBoxOk 18
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_33 :
    b6r1_00_odBoxOk 18
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_34 :
    b6r1_00_odBoxOk 18
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_35 :
    b6r1_00_odBoxOk 18
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_36 :
    b6r1_00_odBoxOk 18
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_37 :
    b6r1_00_odBoxOk 18
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_38 :
    b6r1_00_odBoxOk 18
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_39 :
    b6r1_00_odBoxOk 18
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od18_40 :
    b6r1_00_odBoxOk 18
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 18
      48 1 19 1 b6r1_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od18_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_00_od19_0 :
    b6r1_00_odBoxOk 19
      ⟨80, 81, 4, 28, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_1 :
    b6r1_00_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_2 :
    b6r1_00_odBoxOk 19
      ⟨82, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_3 :
    b6r1_00_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_4 :
    b6r1_00_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_5 :
    b6r1_00_odBoxOk 19
      ⟨85, 86, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_6 :
    b6r1_00_odBoxOk 19
      ⟨86, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_7 :
    b6r1_00_odBoxOk 19
      ⟨87, 88, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_8 :
    b6r1_00_odBoxOk 19
      ⟨88, 89, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_9 :
    b6r1_00_odBoxOk 19
      ⟨89, 91, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_10 :
    b6r1_00_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_11 :
    b6r1_00_odBoxOk 19
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_12 :
    b6r1_00_odBoxOk 19
      ⟨95, 97, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_13 :
    b6r1_00_odBoxOk 19
      ⟨97, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_14 :
    b6r1_00_odBoxOk 19
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_15 :
    b6r1_00_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_16 :
    b6r1_00_odBoxOk 19
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_17 :
    b6r1_00_odBoxOk 19
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_18 :
    b6r1_00_odBoxOk 19
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_19 :
    b6r1_00_odBoxOk 19
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_20 :
    b6r1_00_odBoxOk 19
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_21 :
    b6r1_00_odBoxOk 19
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_22 :
    b6r1_00_odBoxOk 19
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_23 :
    b6r1_00_odBoxOk 19
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_24 :
    b6r1_00_odBoxOk 19
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_25 :
    b6r1_00_odBoxOk 19
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_26 :
    b6r1_00_odBoxOk 19
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_27 :
    b6r1_00_odBoxOk 19
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_28 :
    b6r1_00_odBoxOk 19
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_29 :
    b6r1_00_odBoxOk 19
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_30 :
    b6r1_00_odBoxOk 19
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_31 :
    b6r1_00_odBoxOk 19
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_32 :
    b6r1_00_odBoxOk 19
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_33 :
    b6r1_00_odBoxOk 19
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_34 :
    b6r1_00_odBoxOk 19
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_35 :
    b6r1_00_odBoxOk 19
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_36 :
    b6r1_00_odBoxOk 19
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_37 :
    b6r1_00_odBoxOk 19
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_38 :
    b6r1_00_odBoxOk 19
      ⟨147, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_39 :
    b6r1_00_odBoxOk 19
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_40 :
    b6r1_00_odBoxOk 19
      ⟨151, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_41 :
    b6r1_00_odBoxOk 19
      ⟨153, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_42 :
    b6r1_00_odBoxOk 19
      ⟨155, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_43 :
    b6r1_00_odBoxOk 19
      ⟨157, 159, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_44 :
    b6r1_00_odBoxOk 19
      ⟨159, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_45 :
    b6r1_00_odBoxOk 19
      ⟨161, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_46 :
    b6r1_00_odBoxOk 19
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_47 :
    b6r1_00_odBoxOk 19
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_48 :
    b6r1_00_odBoxOk 19
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_49 :
    b6r1_00_odBoxOk 19
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_50 :
    b6r1_00_odBoxOk 19
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_51 :
    b6r1_00_odBoxOk 19
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od19_52 :
    b6r1_00_odBoxOk 19
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 19
      48 1 20 1 b6r1_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od19_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_00_od20_0 :
    b6r1_00_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_1 :
    b6r1_00_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_2 :
    b6r1_00_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_3 :
    b6r1_00_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_4 :
    b6r1_00_odBoxOk 20
      ⟨88, 89, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_5 :
    b6r1_00_odBoxOk 20
      ⟨89, 90, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_6 :
    b6r1_00_odBoxOk 20
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_7 :
    b6r1_00_odBoxOk 20
      ⟨91, 92, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_8 :
    b6r1_00_odBoxOk 20
      ⟨46, 47, 2, 25, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_9 :
    b6r1_00_odBoxOk 20
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_10 :
    b6r1_00_odBoxOk 20
      ⟨48, 49, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_11 :
    b6r1_00_odBoxOk 20
      ⟨49, 50, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_12 :
    b6r1_00_odBoxOk 20
      ⟨50, 51, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_13 :
    b6r1_00_odBoxOk 20
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_14 :
    b6r1_00_odBoxOk 20
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_15 :
    b6r1_00_odBoxOk 20
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_16 :
    b6r1_00_odBoxOk 20
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_17 :
    b6r1_00_odBoxOk 20
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_18 :
    b6r1_00_odBoxOk 20
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_19 :
    b6r1_00_odBoxOk 20
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_20 :
    b6r1_00_odBoxOk 20
      ⟨29, 30, 1, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_21 :
    b6r1_00_odBoxOk 20
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_22 :
    b6r1_00_odBoxOk 20
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_23 :
    b6r1_00_odBoxOk 20
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_24 :
    b6r1_00_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_25 :
    b6r1_00_odBoxOk 20
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_26 :
    b6r1_00_odBoxOk 20
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_27 :
    b6r1_00_odBoxOk 20
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_28 :
    b6r1_00_odBoxOk 20
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_29 :
    b6r1_00_odBoxOk 20
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_30 :
    b6r1_00_odBoxOk 20
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_31 :
    b6r1_00_odBoxOk 20
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_32 :
    b6r1_00_odBoxOk 20
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_33 :
    b6r1_00_odBoxOk 20
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_34 :
    b6r1_00_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od20_35 :
    b6r1_00_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 20
      48 1 21 1 b6r1_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od20_35 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
