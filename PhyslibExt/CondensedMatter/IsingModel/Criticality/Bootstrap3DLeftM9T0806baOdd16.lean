/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCore

/-!
# Mixed Odd Chunk 16 for `[0.5165,0.51675]x[1.399,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [35..48]` for `m9t08_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06ba_od35_0 :
    m9t08_06ba_odBoxOk 35
      ⟨72, 73, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_1 :
    m9t08_06ba_odBoxOk 35
      ⟨146, 147, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_2 :
    m9t08_06ba_odBoxOk 35
      ⟨147, 149, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_3 :
    m9t08_06ba_odBoxOk 35
      ⟨149, 151, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_4 :
    m9t08_06ba_odBoxOk 35
      ⟨151, 153, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_5 :
    m9t08_06ba_odBoxOk 35
      ⟨153, 157, 4, 22, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_6 :
    m9t08_06ba_odBoxOk 35
      ⟨157, 161, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_7 :
    m9t08_06ba_odBoxOk 35
      ⟨161, 165, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_8 :
    m9t08_06ba_odBoxOk 35
      ⟨165, 169, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_9 :
    m9t08_06ba_odBoxOk 35
      ⟨169, 173, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_10 :
    m9t08_06ba_odBoxOk 35
      ⟨173, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_11 :
    m9t08_06ba_odBoxOk 35
      ⟨177, 181, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_12 :
    m9t08_06ba_odBoxOk 35
      ⟨181, 185, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_13 :
    m9t08_06ba_odBoxOk 35
      ⟨185, 189, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_14 :
    m9t08_06ba_odBoxOk 35
      ⟨189, 193, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_15 :
    m9t08_06ba_odBoxOk 35
      ⟨193, 201, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_16 :
    m9t08_06ba_odBoxOk 35
      ⟨201, 209, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_17 :
    m9t08_06ba_odBoxOk 35
      ⟨209, 217, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_18 :
    m9t08_06ba_odBoxOk 35
      ⟨217, 225, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_19 :
    m9t08_06ba_odBoxOk 35
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od35_20 :
    m9t08_06ba_odBoxOk 35
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 35
      60 1 36 1 m9t08_06ba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od35_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od36_0 :
    m9t08_06ba_odBoxOk 36
      ⟨74, 75, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_1 :
    m9t08_06ba_odBoxOk 36
      ⟨150, 151, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_2 :
    m9t08_06ba_odBoxOk 36
      ⟨151, 153, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_3 :
    m9t08_06ba_odBoxOk 36
      ⟨153, 155, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_4 :
    m9t08_06ba_odBoxOk 36
      ⟨155, 157, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_5 :
    m9t08_06ba_odBoxOk 36
      ⟨157, 159, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_6 :
    m9t08_06ba_odBoxOk 36
      ⟨159, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_7 :
    m9t08_06ba_odBoxOk 36
      ⟨161, 163, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_8 :
    m9t08_06ba_odBoxOk 36
      ⟨163, 167, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_9 :
    m9t08_06ba_odBoxOk 36
      ⟨167, 171, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_10 :
    m9t08_06ba_odBoxOk 36
      ⟨171, 175, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_11 :
    m9t08_06ba_odBoxOk 36
      ⟨175, 179, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_12 :
    m9t08_06ba_odBoxOk 36
      ⟨179, 183, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_13 :
    m9t08_06ba_odBoxOk 36
      ⟨183, 187, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_14 :
    m9t08_06ba_odBoxOk 36
      ⟨187, 191, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_15 :
    m9t08_06ba_odBoxOk 36
      ⟨191, 195, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_16 :
    m9t08_06ba_odBoxOk 36
      ⟨195, 199, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_17 :
    m9t08_06ba_odBoxOk 36
      ⟨199, 203, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_18 :
    m9t08_06ba_odBoxOk 36
      ⟨203, 211, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_19 :
    m9t08_06ba_odBoxOk 36
      ⟨211, 219, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_20 :
    m9t08_06ba_odBoxOk 36
      ⟨219, 227, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_21 :
    m9t08_06ba_odBoxOk 36
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od36_22 :
    m9t08_06ba_odBoxOk 36
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 36
      60 1 37 1 m9t08_06ba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od36_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od37_0 :
    m9t08_06ba_odBoxOk 37
      ⟨76, 77, 2, 22, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_1 :
    m9t08_06ba_odBoxOk 37
      ⟨154, 155, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_2 :
    m9t08_06ba_odBoxOk 37
      ⟨155, 157, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_3 :
    m9t08_06ba_odBoxOk 37
      ⟨157, 159, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_4 :
    m9t08_06ba_odBoxOk 37
      ⟨159, 161, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_5 :
    m9t08_06ba_odBoxOk 37
      ⟨161, 165, 4, 20, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_6 :
    m9t08_06ba_odBoxOk 37
      ⟨165, 169, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_7 :
    m9t08_06ba_odBoxOk 37
      ⟨169, 173, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_8 :
    m9t08_06ba_odBoxOk 37
      ⟨173, 177, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_9 :
    m9t08_06ba_odBoxOk 37
      ⟨177, 181, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_10 :
    m9t08_06ba_odBoxOk 37
      ⟨181, 185, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_11 :
    m9t08_06ba_odBoxOk 37
      ⟨185, 189, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_12 :
    m9t08_06ba_odBoxOk 37
      ⟨189, 193, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_13 :
    m9t08_06ba_odBoxOk 37
      ⟨193, 197, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_14 :
    m9t08_06ba_odBoxOk 37
      ⟨197, 205, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_15 :
    m9t08_06ba_odBoxOk 37
      ⟨205, 213, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_16 :
    m9t08_06ba_odBoxOk 37
      ⟨213, 221, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_17 :
    m9t08_06ba_odBoxOk 37
      ⟨221, 229, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_18 :
    m9t08_06ba_odBoxOk 37
      ⟨458, 469, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od37_19 :
    m9t08_06ba_odBoxOk 37
      ⟨469, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 37
      60 1 38 1 m9t08_06ba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od37_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od38_0 :
    m9t08_06ba_odBoxOk 38
      ⟨78, 79, 2, 21, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_1 :
    m9t08_06ba_odBoxOk 38
      ⟨79, 80, 2, 21, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_2 :
    m9t08_06ba_odBoxOk 38
      ⟨80, 81, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_3 :
    m9t08_06ba_odBoxOk 38
      ⟨81, 82, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_4 :
    m9t08_06ba_odBoxOk 38
      ⟨82, 83, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_5 :
    m9t08_06ba_odBoxOk 38
      ⟨83, 84, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_6 :
    m9t08_06ba_odBoxOk 38
      ⟨84, 85, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_7 :
    m9t08_06ba_odBoxOk 38
      ⟨85, 87, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_8 :
    m9t08_06ba_odBoxOk 38
      ⟨87, 89, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_9 :
    m9t08_06ba_odBoxOk 38
      ⟨89, 91, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_10 :
    m9t08_06ba_odBoxOk 38
      ⟨91, 93, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_11 :
    m9t08_06ba_odBoxOk 38
      ⟨93, 95, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_12 :
    m9t08_06ba_odBoxOk 38
      ⟨95, 97, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_13 :
    m9t08_06ba_odBoxOk 38
      ⟨97, 99, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_14 :
    m9t08_06ba_odBoxOk 38
      ⟨99, 101, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_15 :
    m9t08_06ba_odBoxOk 38
      ⟨101, 103, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_16 :
    m9t08_06ba_odBoxOk 38
      ⟨103, 107, 2, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_17 :
    m9t08_06ba_odBoxOk 38
      ⟨107, 111, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_18 :
    m9t08_06ba_odBoxOk 38
      ⟨111, 115, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od38_19 :
    m9t08_06ba_odBoxOk 38
      ⟨115, 120, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 38
      60 1 39 1 m9t08_06ba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od38_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od39_0 :
    m9t08_06ba_odBoxOk 39
      ⟨80, 81, 2, 20, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_1 :
    m9t08_06ba_odBoxOk 39
      ⟨162, 163, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_2 :
    m9t08_06ba_odBoxOk 39
      ⟨163, 165, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_3 :
    m9t08_06ba_odBoxOk 39
      ⟨165, 167, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_4 :
    m9t08_06ba_odBoxOk 39
      ⟨167, 171, 4, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_5 :
    m9t08_06ba_odBoxOk 39
      ⟨171, 175, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_6 :
    m9t08_06ba_odBoxOk 39
      ⟨175, 179, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_7 :
    m9t08_06ba_odBoxOk 39
      ⟨179, 183, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_8 :
    m9t08_06ba_odBoxOk 39
      ⟨183, 187, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_9 :
    m9t08_06ba_odBoxOk 39
      ⟨187, 191, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_10 :
    m9t08_06ba_odBoxOk 39
      ⟨191, 195, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_11 :
    m9t08_06ba_odBoxOk 39
      ⟨195, 199, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_12 :
    m9t08_06ba_odBoxOk 39
      ⟨199, 203, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_13 :
    m9t08_06ba_odBoxOk 39
      ⟨203, 211, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_14 :
    m9t08_06ba_odBoxOk 39
      ⟨211, 219, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_15 :
    m9t08_06ba_odBoxOk 39
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_16 :
    m9t08_06ba_odBoxOk 39
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od39_17 :
    m9t08_06ba_odBoxOk 39
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 39
      60 1 40 1 m9t08_06ba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od39_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od40_0 :
    m9t08_06ba_odBoxOk 40
      ⟨82, 83, 2, 19, 8, 3, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_1 :
    m9t08_06ba_odBoxOk 40
      ⟨83, 84, 2, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_2 :
    m9t08_06ba_odBoxOk 40
      ⟨84, 85, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_3 :
    m9t08_06ba_odBoxOk 40
      ⟨85, 86, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_4 :
    m9t08_06ba_odBoxOk 40
      ⟨86, 87, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_5 :
    m9t08_06ba_odBoxOk 40
      ⟨87, 88, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_6 :
    m9t08_06ba_odBoxOk 40
      ⟨44, 45, 1, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_7 :
    m9t08_06ba_odBoxOk 40
      ⟨45, 46, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_8 :
    m9t08_06ba_odBoxOk 40
      ⟨46, 47, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_9 :
    m9t08_06ba_odBoxOk 40
      ⟨47, 48, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_10 :
    m9t08_06ba_odBoxOk 40
      ⟨48, 49, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_11 :
    m9t08_06ba_odBoxOk 40
      ⟨49, 50, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_12 :
    m9t08_06ba_odBoxOk 40
      ⟨50, 51, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_13 :
    m9t08_06ba_odBoxOk 40
      ⟨51, 52, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_14 :
    m9t08_06ba_odBoxOk 40
      ⟨52, 53, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_15 :
    m9t08_06ba_odBoxOk 40
      ⟨53, 55, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_16 :
    m9t08_06ba_odBoxOk 40
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_17 :
    m9t08_06ba_odBoxOk 40
      ⟨114, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od40_18 :
    m9t08_06ba_odBoxOk 40
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 40
      60 1 41 1 m9t08_06ba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od40_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od41_0 :
    m9t08_06ba_odBoxOk 41
      ⟨84, 85, 2, 18, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_1 :
    m9t08_06ba_odBoxOk 41
      ⟨170, 171, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_2 :
    m9t08_06ba_odBoxOk 41
      ⟨171, 173, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_3 :
    m9t08_06ba_odBoxOk 41
      ⟨173, 175, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_4 :
    m9t08_06ba_odBoxOk 41
      ⟨175, 179, 4, 17, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_5 :
    m9t08_06ba_odBoxOk 41
      ⟨179, 183, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_6 :
    m9t08_06ba_odBoxOk 41
      ⟨183, 187, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_7 :
    m9t08_06ba_odBoxOk 41
      ⟨187, 191, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_8 :
    m9t08_06ba_odBoxOk 41
      ⟨191, 195, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_9 :
    m9t08_06ba_odBoxOk 41
      ⟨195, 199, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_10 :
    m9t08_06ba_odBoxOk 41
      ⟨199, 203, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_11 :
    m9t08_06ba_odBoxOk 41
      ⟨203, 207, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_12 :
    m9t08_06ba_odBoxOk 41
      ⟨207, 215, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_13 :
    m9t08_06ba_odBoxOk 41
      ⟨215, 223, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_14 :
    m9t08_06ba_odBoxOk 41
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od41_15 :
    m9t08_06ba_odBoxOk 41
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 41
      60 1 42 1 m9t08_06ba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od41_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od42_0 :
    m9t08_06ba_odBoxOk 42
      ⟨86, 87, 2, 17, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_1 :
    m9t08_06ba_odBoxOk 42
      ⟨87, 88, 2, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_2 :
    m9t08_06ba_odBoxOk 42
      ⟨88, 89, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_3 :
    m9t08_06ba_odBoxOk 42
      ⟨89, 90, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_4 :
    m9t08_06ba_odBoxOk 42
      ⟨90, 91, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_5 :
    m9t08_06ba_odBoxOk 42
      ⟨91, 93, 2, 15, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_6 :
    m9t08_06ba_odBoxOk 42
      ⟨93, 95, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_7 :
    m9t08_06ba_odBoxOk 42
      ⟨95, 97, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_8 :
    m9t08_06ba_odBoxOk 42
      ⟨97, 99, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_9 :
    m9t08_06ba_odBoxOk 42
      ⟨99, 101, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_10 :
    m9t08_06ba_odBoxOk 42
      ⟨101, 103, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_11 :
    m9t08_06ba_odBoxOk 42
      ⟨103, 105, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_12 :
    m9t08_06ba_odBoxOk 42
      ⟨105, 107, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_13 :
    m9t08_06ba_odBoxOk 42
      ⟨107, 109, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_14 :
    m9t08_06ba_odBoxOk 42
      ⟨109, 113, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_15 :
    m9t08_06ba_odBoxOk 42
      ⟨226, 233, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od42_16 :
    m9t08_06ba_odBoxOk 42
      ⟨233, 240, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 42
      60 1 43 1 m9t08_06ba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od42_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od43_0 :
    m9t08_06ba_odBoxOk 43
      ⟨88, 89, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_1 :
    m9t08_06ba_odBoxOk 43
      ⟨178, 179, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_2 :
    m9t08_06ba_odBoxOk 43
      ⟨179, 181, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_3 :
    m9t08_06ba_odBoxOk 43
      ⟨181, 183, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_4 :
    m9t08_06ba_odBoxOk 43
      ⟨183, 187, 4, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_5 :
    m9t08_06ba_odBoxOk 43
      ⟨187, 191, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_6 :
    m9t08_06ba_odBoxOk 43
      ⟨191, 195, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_7 :
    m9t08_06ba_odBoxOk 43
      ⟨195, 199, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_8 :
    m9t08_06ba_odBoxOk 43
      ⟨199, 203, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_9 :
    m9t08_06ba_odBoxOk 43
      ⟨203, 207, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_10 :
    m9t08_06ba_odBoxOk 43
      ⟨207, 211, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_11 :
    m9t08_06ba_odBoxOk 43
      ⟨211, 219, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_12 :
    m9t08_06ba_odBoxOk 43
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_13 :
    m9t08_06ba_odBoxOk 43
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od43_14 :
    m9t08_06ba_odBoxOk 43
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 43
      60 1 44 1 m9t08_06ba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od43_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od44_0 :
    m9t08_06ba_odBoxOk 44
      ⟨90, 91, 2, 15, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_1 :
    m9t08_06ba_odBoxOk 44
      ⟨91, 92, 2, 15, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_2 :
    m9t08_06ba_odBoxOk 44
      ⟨92, 93, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_3 :
    m9t08_06ba_odBoxOk 44
      ⟨93, 94, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_4 :
    m9t08_06ba_odBoxOk 44
      ⟨47, 48, 1, 13, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_5 :
    m9t08_06ba_odBoxOk 44
      ⟨48, 49, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_6 :
    m9t08_06ba_odBoxOk 44
      ⟨49, 50, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_7 :
    m9t08_06ba_odBoxOk 44
      ⟨50, 51, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_8 :
    m9t08_06ba_odBoxOk 44
      ⟨51, 52, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_9 :
    m9t08_06ba_odBoxOk 44
      ⟨52, 53, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_10 :
    m9t08_06ba_odBoxOk 44
      ⟨53, 54, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_11 :
    m9t08_06ba_odBoxOk 44
      ⟨54, 55, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_12 :
    m9t08_06ba_odBoxOk 44
      ⟨55, 56, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_13 :
    m9t08_06ba_odBoxOk 44
      ⟨56, 58, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od44_14 :
    m9t08_06ba_odBoxOk 44
      ⟨58, 60, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 44
      60 1 45 1 m9t08_06ba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od44_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od45_0 :
    m9t08_06ba_odBoxOk 45
      ⟨92, 93, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_1 :
    m9t08_06ba_odBoxOk 45
      ⟨186, 187, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_2 :
    m9t08_06ba_odBoxOk 45
      ⟨187, 189, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_3 :
    m9t08_06ba_odBoxOk 45
      ⟨189, 191, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_4 :
    m9t08_06ba_odBoxOk 45
      ⟨191, 195, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_5 :
    m9t08_06ba_odBoxOk 45
      ⟨195, 199, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_6 :
    m9t08_06ba_odBoxOk 45
      ⟨199, 203, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_7 :
    m9t08_06ba_odBoxOk 45
      ⟨203, 207, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_8 :
    m9t08_06ba_odBoxOk 45
      ⟨207, 211, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_9 :
    m9t08_06ba_odBoxOk 45
      ⟨211, 215, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_10 :
    m9t08_06ba_odBoxOk 45
      ⟨215, 219, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_11 :
    m9t08_06ba_odBoxOk 45
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_12 :
    m9t08_06ba_odBoxOk 45
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od45_13 :
    m9t08_06ba_odBoxOk 45
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 45
      60 1 46 1 m9t08_06ba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od45_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od46_0 :
    m9t08_06ba_odBoxOk 46
      ⟨94, 95, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_1 :
    m9t08_06ba_odBoxOk 46
      ⟨95, 96, 2, 13, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_2 :
    m9t08_06ba_odBoxOk 46
      ⟨96, 97, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_3 :
    m9t08_06ba_odBoxOk 46
      ⟨97, 98, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_4 :
    m9t08_06ba_odBoxOk 46
      ⟨49, 50, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_5 :
    m9t08_06ba_odBoxOk 46
      ⟨50, 51, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_6 :
    m9t08_06ba_odBoxOk 46
      ⟨51, 52, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_7 :
    m9t08_06ba_odBoxOk 46
      ⟨52, 53, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_8 :
    m9t08_06ba_odBoxOk 46
      ⟨53, 54, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_9 :
    m9t08_06ba_odBoxOk 46
      ⟨54, 55, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_10 :
    m9t08_06ba_odBoxOk 46
      ⟨55, 56, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_11 :
    m9t08_06ba_odBoxOk 46
      ⟨56, 57, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_12 :
    m9t08_06ba_odBoxOk 46
      ⟨57, 58, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od46_13 :
    m9t08_06ba_odBoxOk 46
      ⟨58, 60, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 46
      60 1 47 1 m9t08_06ba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od46_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od47_0 :
    m9t08_06ba_odBoxOk 47
      ⟨96, 97, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_1 :
    m9t08_06ba_odBoxOk 47
      ⟨194, 195, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_2 :
    m9t08_06ba_odBoxOk 47
      ⟨195, 197, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_3 :
    m9t08_06ba_odBoxOk 47
      ⟨197, 199, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_4 :
    m9t08_06ba_odBoxOk 47
      ⟨199, 203, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_5 :
    m9t08_06ba_odBoxOk 47
      ⟨203, 207, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_6 :
    m9t08_06ba_odBoxOk 47
      ⟨207, 211, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_7 :
    m9t08_06ba_odBoxOk 47
      ⟨211, 215, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_8 :
    m9t08_06ba_odBoxOk 47
      ⟨215, 219, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_9 :
    m9t08_06ba_odBoxOk 47
      ⟨219, 223, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_10 :
    m9t08_06ba_odBoxOk 47
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_11 :
    m9t08_06ba_odBoxOk 47
      ⟨462, 471, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od47_12 :
    m9t08_06ba_odBoxOk 47
      ⟨471, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od47_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 47
      60 1 48 1 m9t08_06ba_od47_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od47_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_06ba_od48_0 :
    m9t08_06ba_odBoxOk 48
      ⟨98, 99, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_1 :
    m9t08_06ba_odBoxOk 48
      ⟨99, 100, 2, 11, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_2 :
    m9t08_06ba_odBoxOk 48
      ⟨100, 101, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_3 :
    m9t08_06ba_odBoxOk 48
      ⟨101, 102, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_4 :
    m9t08_06ba_odBoxOk 48
      ⟨51, 52, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_5 :
    m9t08_06ba_odBoxOk 48
      ⟨52, 53, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_6 :
    m9t08_06ba_odBoxOk 48
      ⟨53, 54, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_7 :
    m9t08_06ba_odBoxOk 48
      ⟨54, 55, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_8 :
    m9t08_06ba_odBoxOk 48
      ⟨55, 56, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_9 :
    m9t08_06ba_odBoxOk 48
      ⟨56, 57, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_10 :
    m9t08_06ba_odBoxOk 48
      ⟨57, 58, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_11 :
    m9t08_06ba_odBoxOk 48
      ⟨58, 59, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od48_12 :
    m9t08_06ba_odBoxOk 48
      ⟨59, 60, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_06ba_od48_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 48
      60 1 49 1 m9t08_06ba_od48_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od48_12 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
