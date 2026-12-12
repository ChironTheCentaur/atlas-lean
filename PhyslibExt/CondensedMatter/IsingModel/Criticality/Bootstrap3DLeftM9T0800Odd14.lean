/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0800Core

/-!
# Mixed Odd Chunk 14 for `[0.515,0.516]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [18..21]` for `m9t08_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_00_od18_0 :
    m9t08_00_odBoxOk 18
      ⟨76, 77, 4, 41, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_1 :
    m9t08_00_odBoxOk 18
      ⟨77, 78, 4, 41, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_2 :
    m9t08_00_odBoxOk 18
      ⟨78, 79, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_3 :
    m9t08_00_odBoxOk 18
      ⟨79, 80, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_4 :
    m9t08_00_odBoxOk 18
      ⟨80, 81, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_5 :
    m9t08_00_odBoxOk 18
      ⟨81, 82, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_6 :
    m9t08_00_odBoxOk 18
      ⟨82, 83, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_7 :
    m9t08_00_odBoxOk 18
      ⟨83, 84, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_8 :
    m9t08_00_odBoxOk 18
      ⟨84, 85, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_9 :
    m9t08_00_odBoxOk 18
      ⟨85, 86, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_10 :
    m9t08_00_odBoxOk 18
      ⟨86, 87, 4, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_11 :
    m9t08_00_odBoxOk 18
      ⟨87, 88, 4, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_12 :
    m9t08_00_odBoxOk 18
      ⟨44, 45, 2, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_13 :
    m9t08_00_odBoxOk 18
      ⟨45, 46, 2, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_14 :
    m9t08_00_odBoxOk 18
      ⟨46, 47, 2, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_15 :
    m9t08_00_odBoxOk 18
      ⟨47, 48, 2, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_16 :
    m9t08_00_odBoxOk 18
      ⟨48, 49, 2, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_17 :
    m9t08_00_odBoxOk 18
      ⟨49, 50, 2, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_18 :
    m9t08_00_odBoxOk 18
      ⟨50, 51, 2, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_19 :
    m9t08_00_odBoxOk 18
      ⟨51, 52, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_20 :
    m9t08_00_odBoxOk 18
      ⟨52, 53, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_21 :
    m9t08_00_odBoxOk 18
      ⟨53, 54, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_22 :
    m9t08_00_odBoxOk 18
      ⟨54, 55, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_23 :
    m9t08_00_odBoxOk 18
      ⟨55, 56, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_24 :
    m9t08_00_odBoxOk 18
      ⟨28, 29, 1, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_25 :
    m9t08_00_odBoxOk 18
      ⟨29, 30, 1, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_26 :
    m9t08_00_odBoxOk 18
      ⟨30, 31, 1, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_27 :
    m9t08_00_odBoxOk 18
      ⟨31, 32, 1, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_28 :
    m9t08_00_odBoxOk 18
      ⟨32, 33, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_29 :
    m9t08_00_odBoxOk 18
      ⟨33, 34, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_30 :
    m9t08_00_odBoxOk 18
      ⟨34, 35, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_31 :
    m9t08_00_odBoxOk 18
      ⟨35, 36, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_32 :
    m9t08_00_odBoxOk 18
      ⟨36, 37, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_33 :
    m9t08_00_odBoxOk 18
      ⟨37, 38, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_34 :
    m9t08_00_odBoxOk 18
      ⟨38, 39, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_35 :
    m9t08_00_odBoxOk 18
      ⟨39, 40, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_36 :
    m9t08_00_odBoxOk 18
      ⟨40, 41, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_37 :
    m9t08_00_odBoxOk 18
      ⟨41, 42, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_38 :
    m9t08_00_odBoxOk 18
      ⟨42, 43, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_39 :
    m9t08_00_odBoxOk 18
      ⟨43, 45, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_40 :
    m9t08_00_odBoxOk 18
      ⟨45, 47, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_41 :
    m9t08_00_odBoxOk 18
      ⟨47, 49, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_42 :
    m9t08_00_odBoxOk 18
      ⟨49, 51, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_43 :
    m9t08_00_odBoxOk 18
      ⟨51, 53, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_44 :
    m9t08_00_odBoxOk 18
      ⟨53, 55, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_45 :
    m9t08_00_odBoxOk 18
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_46 :
    m9t08_00_odBoxOk 18
      ⟨114, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od18_47 :
    m9t08_00_odBoxOk 18
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_00_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 18
      60 1 19 1 m9t08_00_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od18_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_00_od19_0 :
    m9t08_00_odBoxOk 19
      ⟨80, 81, 4, 40, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_1 :
    m9t08_00_odBoxOk 19
      ⟨81, 82, 4, 40, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_2 :
    m9t08_00_odBoxOk 19
      ⟨82, 83, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_3 :
    m9t08_00_odBoxOk 19
      ⟨83, 84, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_4 :
    m9t08_00_odBoxOk 19
      ⟨84, 85, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_5 :
    m9t08_00_odBoxOk 19
      ⟨85, 86, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_6 :
    m9t08_00_odBoxOk 19
      ⟨86, 87, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_7 :
    m9t08_00_odBoxOk 19
      ⟨87, 89, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_8 :
    m9t08_00_odBoxOk 19
      ⟨89, 91, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_9 :
    m9t08_00_odBoxOk 19
      ⟨91, 93, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_10 :
    m9t08_00_odBoxOk 19
      ⟨93, 95, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_11 :
    m9t08_00_odBoxOk 19
      ⟨95, 97, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_12 :
    m9t08_00_odBoxOk 19
      ⟨97, 99, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_13 :
    m9t08_00_odBoxOk 19
      ⟨99, 101, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_14 :
    m9t08_00_odBoxOk 19
      ⟨101, 105, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_15 :
    m9t08_00_odBoxOk 19
      ⟨105, 109, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_16 :
    m9t08_00_odBoxOk 19
      ⟨109, 113, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_17 :
    m9t08_00_odBoxOk 19
      ⟨113, 117, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_18 :
    m9t08_00_odBoxOk 19
      ⟨117, 121, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_19 :
    m9t08_00_odBoxOk 19
      ⟨121, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_20 :
    m9t08_00_odBoxOk 19
      ⟨125, 129, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_21 :
    m9t08_00_odBoxOk 19
      ⟨129, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_22 :
    m9t08_00_odBoxOk 19
      ⟨133, 137, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_23 :
    m9t08_00_odBoxOk 19
      ⟨137, 141, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_24 :
    m9t08_00_odBoxOk 19
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_25 :
    m9t08_00_odBoxOk 19
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_26 :
    m9t08_00_odBoxOk 19
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_27 :
    m9t08_00_odBoxOk 19
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_28 :
    m9t08_00_odBoxOk 19
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_29 :
    m9t08_00_odBoxOk 19
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_30 :
    m9t08_00_odBoxOk 19
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_31 :
    m9t08_00_odBoxOk 19
      ⟨169, 177, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_32 :
    m9t08_00_odBoxOk 19
      ⟨177, 185, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_33 :
    m9t08_00_odBoxOk 19
      ⟨185, 193, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_34 :
    m9t08_00_odBoxOk 19
      ⟨193, 201, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_35 :
    m9t08_00_odBoxOk 19
      ⟨201, 209, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_36 :
    m9t08_00_odBoxOk 19
      ⟨209, 217, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_37 :
    m9t08_00_odBoxOk 19
      ⟨217, 225, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_38 :
    m9t08_00_odBoxOk 19
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od19_39 :
    m9t08_00_odBoxOk 19
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_00_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 19
      60 1 20 1 m9t08_00_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od19_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_00_od20_0 :
    m9t08_00_odBoxOk 20
      ⟨84, 85, 4, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_1 :
    m9t08_00_odBoxOk 20
      ⟨85, 86, 4, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_2 :
    m9t08_00_odBoxOk 20
      ⟨86, 87, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_3 :
    m9t08_00_odBoxOk 20
      ⟨87, 88, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_4 :
    m9t08_00_odBoxOk 20
      ⟨88, 89, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_5 :
    m9t08_00_odBoxOk 20
      ⟨89, 90, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_6 :
    m9t08_00_odBoxOk 20
      ⟨90, 91, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_7 :
    m9t08_00_odBoxOk 20
      ⟨91, 92, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_8 :
    m9t08_00_odBoxOk 20
      ⟨92, 93, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_9 :
    m9t08_00_odBoxOk 20
      ⟨93, 95, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_10 :
    m9t08_00_odBoxOk 20
      ⟨95, 97, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_11 :
    m9t08_00_odBoxOk 20
      ⟨97, 99, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_12 :
    m9t08_00_odBoxOk 20
      ⟨99, 101, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_13 :
    m9t08_00_odBoxOk 20
      ⟨101, 103, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_14 :
    m9t08_00_odBoxOk 20
      ⟨103, 105, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_15 :
    m9t08_00_odBoxOk 20
      ⟨105, 107, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_16 :
    m9t08_00_odBoxOk 20
      ⟨107, 109, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_17 :
    m9t08_00_odBoxOk 20
      ⟨109, 111, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_18 :
    m9t08_00_odBoxOk 20
      ⟨111, 113, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_19 :
    m9t08_00_odBoxOk 20
      ⟨113, 115, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_20 :
    m9t08_00_odBoxOk 20
      ⟨115, 117, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_21 :
    m9t08_00_odBoxOk 20
      ⟨117, 121, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_22 :
    m9t08_00_odBoxOk 20
      ⟨121, 125, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_23 :
    m9t08_00_odBoxOk 20
      ⟨125, 129, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_24 :
    m9t08_00_odBoxOk 20
      ⟨129, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_25 :
    m9t08_00_odBoxOk 20
      ⟨133, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_26 :
    m9t08_00_odBoxOk 20
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_27 :
    m9t08_00_odBoxOk 20
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_28 :
    m9t08_00_odBoxOk 20
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_29 :
    m9t08_00_odBoxOk 20
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_30 :
    m9t08_00_odBoxOk 20
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_31 :
    m9t08_00_odBoxOk 20
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_32 :
    m9t08_00_odBoxOk 20
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_33 :
    m9t08_00_odBoxOk 20
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_34 :
    m9t08_00_odBoxOk 20
      ⟨169, 173, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_35 :
    m9t08_00_odBoxOk 20
      ⟨173, 181, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_36 :
    m9t08_00_odBoxOk 20
      ⟨181, 189, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_37 :
    m9t08_00_odBoxOk 20
      ⟨189, 197, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_38 :
    m9t08_00_odBoxOk 20
      ⟨197, 205, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_39 :
    m9t08_00_odBoxOk 20
      ⟨205, 213, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_40 :
    m9t08_00_odBoxOk 20
      ⟨213, 221, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_41 :
    m9t08_00_odBoxOk 20
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od20_42 :
    m9t08_00_odBoxOk 20
      ⟨229, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_00_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 20
      60 1 21 1 m9t08_00_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od20_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_00_od21_0 :
    m9t08_00_odBoxOk 21
      ⟨88, 89, 4, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_1 :
    m9t08_00_odBoxOk 21
      ⟨89, 90, 4, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_2 :
    m9t08_00_odBoxOk 21
      ⟨90, 91, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_3 :
    m9t08_00_odBoxOk 21
      ⟨91, 92, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_4 :
    m9t08_00_odBoxOk 21
      ⟨92, 93, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_5 :
    m9t08_00_odBoxOk 21
      ⟨93, 95, 4, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_6 :
    m9t08_00_odBoxOk 21
      ⟨95, 97, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_7 :
    m9t08_00_odBoxOk 21
      ⟨97, 99, 4, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_8 :
    m9t08_00_odBoxOk 21
      ⟨99, 101, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_9 :
    m9t08_00_odBoxOk 21
      ⟨101, 103, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_10 :
    m9t08_00_odBoxOk 21
      ⟨103, 105, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_11 :
    m9t08_00_odBoxOk 21
      ⟨105, 107, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_12 :
    m9t08_00_odBoxOk 21
      ⟨107, 111, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_13 :
    m9t08_00_odBoxOk 21
      ⟨111, 115, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_14 :
    m9t08_00_odBoxOk 21
      ⟨115, 119, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_15 :
    m9t08_00_odBoxOk 21
      ⟨119, 123, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_16 :
    m9t08_00_odBoxOk 21
      ⟨123, 127, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_17 :
    m9t08_00_odBoxOk 21
      ⟨127, 131, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_18 :
    m9t08_00_odBoxOk 21
      ⟨131, 135, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_19 :
    m9t08_00_odBoxOk 21
      ⟨135, 139, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_20 :
    m9t08_00_odBoxOk 21
      ⟨139, 143, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_21 :
    m9t08_00_odBoxOk 21
      ⟨143, 147, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_22 :
    m9t08_00_odBoxOk 21
      ⟨147, 151, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_23 :
    m9t08_00_odBoxOk 21
      ⟨151, 155, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_24 :
    m9t08_00_odBoxOk 21
      ⟨155, 159, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_25 :
    m9t08_00_odBoxOk 21
      ⟨159, 163, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_26 :
    m9t08_00_odBoxOk 21
      ⟨163, 167, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_27 :
    m9t08_00_odBoxOk 21
      ⟨167, 171, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_28 :
    m9t08_00_odBoxOk 21
      ⟨171, 179, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_29 :
    m9t08_00_odBoxOk 21
      ⟨179, 187, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_30 :
    m9t08_00_odBoxOk 21
      ⟨187, 195, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_31 :
    m9t08_00_odBoxOk 21
      ⟨195, 203, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_32 :
    m9t08_00_odBoxOk 21
      ⟨203, 211, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_33 :
    m9t08_00_odBoxOk 21
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_34 :
    m9t08_00_odBoxOk 21
      ⟨219, 227, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_35 :
    m9t08_00_odBoxOk 21
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_00_od21_36 :
    m9t08_00_odBoxOk 21
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_00_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_00_pPos m9t08_00_pNeg m9t08_00_pPosCol m9t08_00_pNegCol
      1030 1032 2796 2797 2000 21
      60 1 22 1 m9t08_00_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_00_od21_36 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
