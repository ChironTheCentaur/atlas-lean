/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06C03aCore

/-!
# Mixed Odd Chunk 12 for `[0.516938,0.516969]x[1.396437,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [17..26]` for `m9t06c_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06c_03a_od17_0 :
    m9t06c_03a_odBoxOk 17
      ⟨72, 73, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_1 :
    m9t06c_03a_odBoxOk 17
      ⟨73, 74, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_2 :
    m9t06c_03a_odBoxOk 17
      ⟨74, 75, 4, 30, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_3 :
    m9t06c_03a_odBoxOk 17
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_4 :
    m9t06c_03a_odBoxOk 17
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_5 :
    m9t06c_03a_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_6 :
    m9t06c_03a_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_7 :
    m9t06c_03a_odBoxOk 17
      ⟨79, 81, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_8 :
    m9t06c_03a_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_9 :
    m9t06c_03a_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_10 :
    m9t06c_03a_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_11 :
    m9t06c_03a_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_12 :
    m9t06c_03a_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_13 :
    m9t06c_03a_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_14 :
    m9t06c_03a_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_15 :
    m9t06c_03a_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_16 :
    m9t06c_03a_odBoxOk 17
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_17 :
    m9t06c_03a_odBoxOk 17
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_18 :
    m9t06c_03a_odBoxOk 17
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_19 :
    m9t06c_03a_odBoxOk 17
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_20 :
    m9t06c_03a_odBoxOk 17
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_21 :
    m9t06c_03a_odBoxOk 17
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_22 :
    m9t06c_03a_odBoxOk 17
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_23 :
    m9t06c_03a_odBoxOk 17
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_24 :
    m9t06c_03a_odBoxOk 17
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_25 :
    m9t06c_03a_odBoxOk 17
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_26 :
    m9t06c_03a_odBoxOk 17
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_27 :
    m9t06c_03a_odBoxOk 17
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_28 :
    m9t06c_03a_odBoxOk 17
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_29 :
    m9t06c_03a_odBoxOk 17
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_30 :
    m9t06c_03a_odBoxOk 17
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_31 :
    m9t06c_03a_odBoxOk 17
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_32 :
    m9t06c_03a_odBoxOk 17
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_33 :
    m9t06c_03a_odBoxOk 17
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_34 :
    m9t06c_03a_odBoxOk 17
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od17_35 :
    m9t06c_03a_odBoxOk 17
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 17
      48 1 18 1 m9t06c_03a_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od17_35 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od18_0 :
    m9t06c_03a_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_1 :
    m9t06c_03a_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_2 :
    m9t06c_03a_odBoxOk 18
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_3 :
    m9t06c_03a_odBoxOk 18
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_4 :
    m9t06c_03a_odBoxOk 18
      ⟨80, 81, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_5 :
    m9t06c_03a_odBoxOk 18
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_6 :
    m9t06c_03a_odBoxOk 18
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_7 :
    m9t06c_03a_odBoxOk 18
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_8 :
    m9t06c_03a_odBoxOk 18
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_9 :
    m9t06c_03a_odBoxOk 18
      ⟨85, 86, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_10 :
    m9t06c_03a_odBoxOk 18
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_11 :
    m9t06c_03a_odBoxOk 18
      ⟨87, 88, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_12 :
    m9t06c_03a_odBoxOk 18
      ⟨88, 89, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_13 :
    m9t06c_03a_odBoxOk 18
      ⟨89, 91, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_14 :
    m9t06c_03a_odBoxOk 18
      ⟨91, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_15 :
    m9t06c_03a_odBoxOk 18
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_16 :
    m9t06c_03a_odBoxOk 18
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_17 :
    m9t06c_03a_odBoxOk 18
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_18 :
    m9t06c_03a_odBoxOk 18
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_19 :
    m9t06c_03a_odBoxOk 18
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_20 :
    m9t06c_03a_odBoxOk 18
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_21 :
    m9t06c_03a_odBoxOk 18
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_22 :
    m9t06c_03a_odBoxOk 18
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_23 :
    m9t06c_03a_odBoxOk 18
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_24 :
    m9t06c_03a_odBoxOk 18
      ⟨111, 115, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_25 :
    m9t06c_03a_odBoxOk 18
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_26 :
    m9t06c_03a_odBoxOk 18
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_27 :
    m9t06c_03a_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_28 :
    m9t06c_03a_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_29 :
    m9t06c_03a_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_30 :
    m9t06c_03a_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_31 :
    m9t06c_03a_odBoxOk 18
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_32 :
    m9t06c_03a_odBoxOk 18
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_33 :
    m9t06c_03a_odBoxOk 18
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_34 :
    m9t06c_03a_odBoxOk 18
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_35 :
    m9t06c_03a_odBoxOk 18
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_36 :
    m9t06c_03a_odBoxOk 18
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_37 :
    m9t06c_03a_odBoxOk 18
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_38 :
    m9t06c_03a_odBoxOk 18
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_39 :
    m9t06c_03a_odBoxOk 18
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od18_40 :
    m9t06c_03a_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 18
      48 1 19 1 m9t06c_03a_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od18_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od19_0 :
    m9t06c_03a_odBoxOk 19
      ⟨80, 81, 4, 28, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_1 :
    m9t06c_03a_odBoxOk 19
      ⟨81, 82, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_2 :
    m9t06c_03a_odBoxOk 19
      ⟨82, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_3 :
    m9t06c_03a_odBoxOk 19
      ⟨83, 84, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_4 :
    m9t06c_03a_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_5 :
    m9t06c_03a_odBoxOk 19
      ⟨85, 86, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_6 :
    m9t06c_03a_odBoxOk 19
      ⟨43, 44, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_7 :
    m9t06c_03a_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_8 :
    m9t06c_03a_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_9 :
    m9t06c_03a_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_10 :
    m9t06c_03a_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_11 :
    m9t06c_03a_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_12 :
    m9t06c_03a_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_13 :
    m9t06c_03a_odBoxOk 19
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_14 :
    m9t06c_03a_odBoxOk 19
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_15 :
    m9t06c_03a_odBoxOk 19
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_16 :
    m9t06c_03a_odBoxOk 19
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_17 :
    m9t06c_03a_odBoxOk 19
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_18 :
    m9t06c_03a_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_19 :
    m9t06c_03a_odBoxOk 19
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_20 :
    m9t06c_03a_odBoxOk 19
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_21 :
    m9t06c_03a_odBoxOk 19
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_22 :
    m9t06c_03a_odBoxOk 19
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_23 :
    m9t06c_03a_odBoxOk 19
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_24 :
    m9t06c_03a_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_25 :
    m9t06c_03a_odBoxOk 19
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_26 :
    m9t06c_03a_odBoxOk 19
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_27 :
    m9t06c_03a_odBoxOk 19
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_28 :
    m9t06c_03a_odBoxOk 19
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_29 :
    m9t06c_03a_odBoxOk 19
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_30 :
    m9t06c_03a_odBoxOk 19
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_31 :
    m9t06c_03a_odBoxOk 19
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od19_32 :
    m9t06c_03a_odBoxOk 19
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 19
      48 1 20 1 m9t06c_03a_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od19_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od20_0 :
    m9t06c_03a_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_1 :
    m9t06c_03a_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_2 :
    m9t06c_03a_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_3 :
    m9t06c_03a_odBoxOk 20
      ⟨87, 88, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_4 :
    m9t06c_03a_odBoxOk 20
      ⟨88, 89, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_5 :
    m9t06c_03a_odBoxOk 20
      ⟨89, 90, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_6 :
    m9t06c_03a_odBoxOk 20
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_7 :
    m9t06c_03a_odBoxOk 20
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_8 :
    m9t06c_03a_odBoxOk 20
      ⟨92, 93, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_9 :
    m9t06c_03a_odBoxOk 20
      ⟨93, 94, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_10 :
    m9t06c_03a_odBoxOk 20
      ⟨47, 48, 2, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_11 :
    m9t06c_03a_odBoxOk 20
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_12 :
    m9t06c_03a_odBoxOk 20
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_13 :
    m9t06c_03a_odBoxOk 20
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_14 :
    m9t06c_03a_odBoxOk 20
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_15 :
    m9t06c_03a_odBoxOk 20
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_16 :
    m9t06c_03a_odBoxOk 20
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_17 :
    m9t06c_03a_odBoxOk 20
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_18 :
    m9t06c_03a_odBoxOk 20
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_19 :
    m9t06c_03a_odBoxOk 20
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_20 :
    m9t06c_03a_odBoxOk 20
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_21 :
    m9t06c_03a_odBoxOk 20
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_22 :
    m9t06c_03a_odBoxOk 20
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_23 :
    m9t06c_03a_odBoxOk 20
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_24 :
    m9t06c_03a_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_25 :
    m9t06c_03a_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_26 :
    m9t06c_03a_odBoxOk 20
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_27 :
    m9t06c_03a_odBoxOk 20
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_28 :
    m9t06c_03a_odBoxOk 20
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_29 :
    m9t06c_03a_odBoxOk 20
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_30 :
    m9t06c_03a_odBoxOk 20
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_31 :
    m9t06c_03a_odBoxOk 20
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_32 :
    m9t06c_03a_odBoxOk 20
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_33 :
    m9t06c_03a_odBoxOk 20
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_34 :
    m9t06c_03a_odBoxOk 20
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_35 :
    m9t06c_03a_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od20_36 :
    m9t06c_03a_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 20
      48 1 21 1 m9t06c_03a_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od20_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od21_0 :
    m9t06c_03a_odBoxOk 21
      ⟨88, 89, 4, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_1 :
    m9t06c_03a_odBoxOk 21
      ⟨89, 90, 4, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_2 :
    m9t06c_03a_odBoxOk 21
      ⟨90, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_3 :
    m9t06c_03a_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_4 :
    m9t06c_03a_odBoxOk 21
      ⟨92, 93, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_5 :
    m9t06c_03a_odBoxOk 21
      ⟨93, 95, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_6 :
    m9t06c_03a_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_7 :
    m9t06c_03a_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_8 :
    m9t06c_03a_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_9 :
    m9t06c_03a_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_10 :
    m9t06c_03a_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_11 :
    m9t06c_03a_odBoxOk 21
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_12 :
    m9t06c_03a_odBoxOk 21
      ⟨107, 111, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_13 :
    m9t06c_03a_odBoxOk 21
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_14 :
    m9t06c_03a_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_15 :
    m9t06c_03a_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_16 :
    m9t06c_03a_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_17 :
    m9t06c_03a_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_18 :
    m9t06c_03a_odBoxOk 21
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_19 :
    m9t06c_03a_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_20 :
    m9t06c_03a_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_21 :
    m9t06c_03a_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_22 :
    m9t06c_03a_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_23 :
    m9t06c_03a_odBoxOk 21
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_24 :
    m9t06c_03a_odBoxOk 21
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_25 :
    m9t06c_03a_odBoxOk 21
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_26 :
    m9t06c_03a_odBoxOk 21
      ⟨163, 171, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_27 :
    m9t06c_03a_odBoxOk 21
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_28 :
    m9t06c_03a_odBoxOk 21
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od21_29 :
    m9t06c_03a_odBoxOk 21
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 21
      48 1 22 1 m9t06c_03a_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od21_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od22_0 :
    m9t06c_03a_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_1 :
    m9t06c_03a_odBoxOk 22
      ⟨93, 94, 4, 25, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_2 :
    m9t06c_03a_odBoxOk 22
      ⟨94, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_3 :
    m9t06c_03a_odBoxOk 22
      ⟨95, 96, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_4 :
    m9t06c_03a_odBoxOk 22
      ⟨96, 97, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_5 :
    m9t06c_03a_odBoxOk 22
      ⟨97, 98, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_6 :
    m9t06c_03a_odBoxOk 22
      ⟨49, 50, 2, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_7 :
    m9t06c_03a_odBoxOk 22
      ⟨50, 51, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_8 :
    m9t06c_03a_odBoxOk 22
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_9 :
    m9t06c_03a_odBoxOk 22
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_10 :
    m9t06c_03a_odBoxOk 22
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_11 :
    m9t06c_03a_odBoxOk 22
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_12 :
    m9t06c_03a_odBoxOk 22
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_13 :
    m9t06c_03a_odBoxOk 22
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_14 :
    m9t06c_03a_odBoxOk 22
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_15 :
    m9t06c_03a_odBoxOk 22
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_16 :
    m9t06c_03a_odBoxOk 22
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_17 :
    m9t06c_03a_odBoxOk 22
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_18 :
    m9t06c_03a_odBoxOk 22
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_19 :
    m9t06c_03a_odBoxOk 22
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_20 :
    m9t06c_03a_odBoxOk 22
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_21 :
    m9t06c_03a_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_22 :
    m9t06c_03a_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_23 :
    m9t06c_03a_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_24 :
    m9t06c_03a_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_25 :
    m9t06c_03a_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_26 :
    m9t06c_03a_odBoxOk 22
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_27 :
    m9t06c_03a_odBoxOk 22
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_28 :
    m9t06c_03a_odBoxOk 22
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_29 :
    m9t06c_03a_odBoxOk 22
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_30 :
    m9t06c_03a_odBoxOk 22
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_31 :
    m9t06c_03a_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od22_32 :
    m9t06c_03a_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 22
      48 1 23 1 m9t06c_03a_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od22_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od23_0 :
    m9t06c_03a_odBoxOk 23
      ⟨96, 97, 4, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_1 :
    m9t06c_03a_odBoxOk 23
      ⟨97, 98, 4, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_2 :
    m9t06c_03a_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_3 :
    m9t06c_03a_odBoxOk 23
      ⟨99, 100, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_4 :
    m9t06c_03a_odBoxOk 23
      ⟨50, 51, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_5 :
    m9t06c_03a_odBoxOk 23
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_6 :
    m9t06c_03a_odBoxOk 23
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_7 :
    m9t06c_03a_odBoxOk 23
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_8 :
    m9t06c_03a_odBoxOk 23
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_9 :
    m9t06c_03a_odBoxOk 23
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_10 :
    m9t06c_03a_odBoxOk 23
      ⟨28, 29, 1, 20, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_11 :
    m9t06c_03a_odBoxOk 23
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_12 :
    m9t06c_03a_odBoxOk 23
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_13 :
    m9t06c_03a_odBoxOk 23
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_14 :
    m9t06c_03a_odBoxOk 23
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_15 :
    m9t06c_03a_odBoxOk 23
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_16 :
    m9t06c_03a_odBoxOk 23
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_17 :
    m9t06c_03a_odBoxOk 23
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_18 :
    m9t06c_03a_odBoxOk 23
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_19 :
    m9t06c_03a_odBoxOk 23
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_20 :
    m9t06c_03a_odBoxOk 23
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_21 :
    m9t06c_03a_odBoxOk 23
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_22 :
    m9t06c_03a_odBoxOk 23
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_23 :
    m9t06c_03a_odBoxOk 23
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_24 :
    m9t06c_03a_odBoxOk 23
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_25 :
    m9t06c_03a_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od23_26 :
    m9t06c_03a_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 23
      48 1 24 1 m9t06c_03a_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od23_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od24_0 :
    m9t06c_03a_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_1 :
    m9t06c_03a_odBoxOk 24
      ⟨101, 102, 4, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_2 :
    m9t06c_03a_odBoxOk 24
      ⟨102, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_3 :
    m9t06c_03a_odBoxOk 24
      ⟨103, 104, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_4 :
    m9t06c_03a_odBoxOk 24
      ⟨52, 53, 2, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_5 :
    m9t06c_03a_odBoxOk 24
      ⟨53, 54, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_6 :
    m9t06c_03a_odBoxOk 24
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_7 :
    m9t06c_03a_odBoxOk 24
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_8 :
    m9t06c_03a_odBoxOk 24
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_9 :
    m9t06c_03a_odBoxOk 24
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_10 :
    m9t06c_03a_odBoxOk 24
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_11 :
    m9t06c_03a_odBoxOk 24
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_12 :
    m9t06c_03a_odBoxOk 24
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_13 :
    m9t06c_03a_odBoxOk 24
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_14 :
    m9t06c_03a_odBoxOk 24
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_15 :
    m9t06c_03a_odBoxOk 24
      ⟨63, 65, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_16 :
    m9t06c_03a_odBoxOk 24
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_17 :
    m9t06c_03a_odBoxOk 24
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_18 :
    m9t06c_03a_odBoxOk 24
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_19 :
    m9t06c_03a_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_20 :
    m9t06c_03a_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_21 :
    m9t06c_03a_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_22 :
    m9t06c_03a_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_23 :
    m9t06c_03a_odBoxOk 24
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_24 :
    m9t06c_03a_odBoxOk 24
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_25 :
    m9t06c_03a_odBoxOk 24
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_26 :
    m9t06c_03a_odBoxOk 24
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_27 :
    m9t06c_03a_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_28 :
    m9t06c_03a_odBoxOk 24
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od24_29 :
    m9t06c_03a_odBoxOk 24
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 24
      48 1 25 1 m9t06c_03a_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od24_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od25_0 :
    m9t06c_03a_odBoxOk 25
      ⟨104, 105, 4, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_1 :
    m9t06c_03a_odBoxOk 25
      ⟨105, 106, 4, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_2 :
    m9t06c_03a_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_3 :
    m9t06c_03a_odBoxOk 25
      ⟨107, 109, 4, 22, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_4 :
    m9t06c_03a_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_5 :
    m9t06c_03a_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_6 :
    m9t06c_03a_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_7 :
    m9t06c_03a_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_8 :
    m9t06c_03a_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_9 :
    m9t06c_03a_odBoxOk 25
      ⟨119, 123, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_10 :
    m9t06c_03a_odBoxOk 25
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_11 :
    m9t06c_03a_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_12 :
    m9t06c_03a_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_13 :
    m9t06c_03a_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_14 :
    m9t06c_03a_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_15 :
    m9t06c_03a_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_16 :
    m9t06c_03a_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_17 :
    m9t06c_03a_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_18 :
    m9t06c_03a_odBoxOk 25
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_19 :
    m9t06c_03a_odBoxOk 25
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_20 :
    m9t06c_03a_odBoxOk 25
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_21 :
    m9t06c_03a_odBoxOk 25
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_22 :
    m9t06c_03a_odBoxOk 25
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_23 :
    m9t06c_03a_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od25_24 :
    m9t06c_03a_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 25
      48 1 26 1 m9t06c_03a_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od25_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06c_03a_od26_0 :
    m9t06c_03a_odBoxOk 26
      ⟨108, 109, 4, 21, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_1 :
    m9t06c_03a_odBoxOk 26
      ⟨109, 110, 4, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_2 :
    m9t06c_03a_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_3 :
    m9t06c_03a_odBoxOk 26
      ⟨111, 113, 4, 21, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_4 :
    m9t06c_03a_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_5 :
    m9t06c_03a_odBoxOk 26
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_6 :
    m9t06c_03a_odBoxOk 26
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_7 :
    m9t06c_03a_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_8 :
    m9t06c_03a_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_9 :
    m9t06c_03a_odBoxOk 26
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_10 :
    m9t06c_03a_odBoxOk 26
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_11 :
    m9t06c_03a_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_12 :
    m9t06c_03a_odBoxOk 26
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_13 :
    m9t06c_03a_odBoxOk 26
      ⟨131, 135, 4, 16, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_14 :
    m9t06c_03a_odBoxOk 26
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_15 :
    m9t06c_03a_odBoxOk 26
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_16 :
    m9t06c_03a_odBoxOk 26
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_17 :
    m9t06c_03a_odBoxOk 26
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_18 :
    m9t06c_03a_odBoxOk 26
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_19 :
    m9t06c_03a_odBoxOk 26
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_20 :
    m9t06c_03a_odBoxOk 26
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_21 :
    m9t06c_03a_odBoxOk 26
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_22 :
    m9t06c_03a_odBoxOk 26
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_23 :
    m9t06c_03a_odBoxOk 26
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_24 :
    m9t06c_03a_odBoxOk 26
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_25 :
    m9t06c_03a_odBoxOk 26
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03a_od26_26 :
    m9t06c_03a_odBoxOk 26
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03a_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03a_pPos m9t06c_03a_pNeg m9t06c_03a_pPosCol m9t06c_03a_pNegCol
      16542 16543 44686 44688 32000 26
      48 1 27 1 m9t06c_03a_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03a_od26_26 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
