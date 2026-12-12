/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi03aCore

/-!
# Mixed Odd Chunk 2 for `[0.5065,0.507]x[1.2625,1.26625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..4]` for `m4hi_03a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_03a_od3_0 :
    m4hi_03a_odBoxOk 3
      ⟨64, 65, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_1 :
    m4hi_03a_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_2 :
    m4hi_03a_odBoxOk 3
      ⟨66, 67, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_3 :
    m4hi_03a_odBoxOk 3
      ⟨67, 68, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_4 :
    m4hi_03a_odBoxOk 3
      ⟨68, 69, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_5 :
    m4hi_03a_odBoxOk 3
      ⟨69, 70, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_6 :
    m4hi_03a_odBoxOk 3
      ⟨70, 71, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_7 :
    m4hi_03a_odBoxOk 3
      ⟨71, 72, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_8 :
    m4hi_03a_odBoxOk 3
      ⟨72, 73, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_9 :
    m4hi_03a_odBoxOk 3
      ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_10 :
    m4hi_03a_odBoxOk 3
      ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_11 :
    m4hi_03a_odBoxOk 3
      ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_12 :
    m4hi_03a_odBoxOk 3
      ⟨76, 77, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_13 :
    m4hi_03a_odBoxOk 3
      ⟨77, 78, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_14 :
    m4hi_03a_odBoxOk 3
      ⟨78, 79, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_15 :
    m4hi_03a_odBoxOk 3
      ⟨79, 80, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_16 :
    m4hi_03a_odBoxOk 3
      ⟨80, 81, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_17 :
    m4hi_03a_odBoxOk 3
      ⟨81, 82, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_18 :
    m4hi_03a_odBoxOk 3
      ⟨41, 42, 8, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_19 :
    m4hi_03a_odBoxOk 3
      ⟨42, 43, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_20 :
    m4hi_03a_odBoxOk 3
      ⟨43, 44, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_21 :
    m4hi_03a_odBoxOk 3
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_22 :
    m4hi_03a_odBoxOk 3
      ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_23 :
    m4hi_03a_odBoxOk 3
      ⟨46, 47, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_24 :
    m4hi_03a_odBoxOk 3
      ⟨47, 48, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_25 :
    m4hi_03a_odBoxOk 3
      ⟨24, 25, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_26 :
    m4hi_03a_odBoxOk 3
      ⟨25, 26, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_27 :
    m4hi_03a_odBoxOk 3
      ⟨26, 27, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_28 :
    m4hi_03a_odBoxOk 3
      ⟨27, 28, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_29 :
    m4hi_03a_odBoxOk 3
      ⟨28, 29, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_30 :
    m4hi_03a_odBoxOk 3
      ⟨29, 31, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_31 :
    m4hi_03a_odBoxOk 3
      ⟨31, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_32 :
    m4hi_03a_odBoxOk 3
      ⟨33, 35, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_33 :
    m4hi_03a_odBoxOk 3
      ⟨35, 37, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_34 :
    m4hi_03a_odBoxOk 3
      ⟨37, 39, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_35 :
    m4hi_03a_odBoxOk 3
      ⟨39, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_36 :
    m4hi_03a_odBoxOk 3
      ⟨41, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_37 :
    m4hi_03a_odBoxOk 3
      ⟨45, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_38 :
    m4hi_03a_odBoxOk 3
      ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_39 :
    m4hi_03a_odBoxOk 3
      ⟨53, 57, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_40 :
    m4hi_03a_odBoxOk 3
      ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_41 :
    m4hi_03a_odBoxOk 3
      ⟨61, 69, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_42 :
    m4hi_03a_odBoxOk 3
      ⟨69, 77, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_43 :
    m4hi_03a_odBoxOk 3
      ⟨77, 85, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_44 :
    m4hi_03a_odBoxOk 3
      ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_45 :
    m4hi_03a_odBoxOk 3
      ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_46 :
    m4hi_03a_odBoxOk 3
      ⟨101, 109, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_47 :
    m4hi_03a_odBoxOk 3
      ⟨109, 125, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_48 :
    m4hi_03a_odBoxOk 3
      ⟨125, 141, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_49 :
    m4hi_03a_odBoxOk 3
      ⟨141, 157, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od3_50 :
    m4hi_03a_odBoxOk 3
      ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_03a_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03a_pPos m4hi_03a_pNeg m4hi_03a_pPosCol m4hi_03a_pNegCol
      2026 2028 5050 5065 4000 3
      40 1 4 1 m4hi_03a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od3_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_03a_od4_0 :
    m4hi_03a_odBoxOk 4
      ⟨40, 41, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_1 :
    m4hi_03a_odBoxOk 4
      ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_2 :
    m4hi_03a_odBoxOk 4
      ⟨42, 43, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_3 :
    m4hi_03a_odBoxOk 4
      ⟨43, 44, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_4 :
    m4hi_03a_odBoxOk 4
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_5 :
    m4hi_03a_odBoxOk 4
      ⟨45, 46, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_6 :
    m4hi_03a_odBoxOk 4
      ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_7 :
    m4hi_03a_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_8 :
    m4hi_03a_odBoxOk 4
      ⟨94, 95, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_9 :
    m4hi_03a_odBoxOk 4
      ⟨95, 96, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_10 :
    m4hi_03a_odBoxOk 4
      ⟨96, 97, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_11 :
    m4hi_03a_odBoxOk 4
      ⟨97, 98, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_12 :
    m4hi_03a_odBoxOk 4
      ⟨98, 99, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_13 :
    m4hi_03a_odBoxOk 4
      ⟨99, 100, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_14 :
    m4hi_03a_odBoxOk 4
      ⟨100, 101, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_15 :
    m4hi_03a_odBoxOk 4
      ⟨101, 103, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_16 :
    m4hi_03a_odBoxOk 4
      ⟨103, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_17 :
    m4hi_03a_odBoxOk 4
      ⟨105, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_18 :
    m4hi_03a_odBoxOk 4
      ⟨107, 109, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_19 :
    m4hi_03a_odBoxOk 4
      ⟨109, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_20 :
    m4hi_03a_odBoxOk 4
      ⟨113, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_21 :
    m4hi_03a_odBoxOk 4
      ⟨117, 121, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_22 :
    m4hi_03a_odBoxOk 4
      ⟨121, 125, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_23 :
    m4hi_03a_odBoxOk 4
      ⟨125, 129, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_24 :
    m4hi_03a_odBoxOk 4
      ⟨129, 133, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_25 :
    m4hi_03a_odBoxOk 4
      ⟨133, 141, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_26 :
    m4hi_03a_odBoxOk 4
      ⟨141, 149, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_27 :
    m4hi_03a_odBoxOk 4
      ⟨149, 157, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_28 :
    m4hi_03a_odBoxOk 4
      ⟨157, 165, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_29 :
    m4hi_03a_odBoxOk 4
      ⟨165, 173, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_30 :
    m4hi_03a_odBoxOk 4
      ⟨173, 181, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_31 :
    m4hi_03a_odBoxOk 4
      ⟨181, 189, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_32 :
    m4hi_03a_odBoxOk 4
      ⟨189, 197, 16, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_33 :
    m4hi_03a_odBoxOk 4
      ⟨197, 213, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_34 :
    m4hi_03a_odBoxOk 4
      ⟨213, 229, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_35 :
    m4hi_03a_odBoxOk 4
      ⟨229, 245, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_36 :
    m4hi_03a_odBoxOk 4
      ⟨245, 261, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_37 :
    m4hi_03a_odBoxOk 4
      ⟨261, 277, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_38 :
    m4hi_03a_odBoxOk 4
      ⟨277, 293, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_39 :
    m4hi_03a_odBoxOk 4
      ⟨293, 309, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_40 :
    m4hi_03a_odBoxOk 4
      ⟨309, 325, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_41 :
    m4hi_03a_odBoxOk 4
      ⟨325, 341, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_42 :
    m4hi_03a_odBoxOk 4
      ⟨341, 373, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_43 :
    m4hi_03a_odBoxOk 4
      ⟨373, 405, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_44 :
    m4hi_03a_odBoxOk 4
      ⟨405, 437, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_45 :
    m4hi_03a_odBoxOk 4
      ⟨437, 469, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_46 :
    m4hi_03a_odBoxOk 4
      ⟨469, 501, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_47 :
    m4hi_03a_odBoxOk 4
      ⟨501, 533, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_48 :
    m4hi_03a_odBoxOk 4
      ⟨533, 565, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_49 :
    m4hi_03a_odBoxOk 4
      ⟨565, 597, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_03a_od4_50 :
    m4hi_03a_odBoxOk 4
      ⟨597, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_03a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_03a_pPos m4hi_03a_pNeg m4hi_03a_pPosCol m4hi_03a_pNegCol
      2026 2028 5050 5065 4000 4
      40 1 5 1 m4hi_03a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_03a_od4_50 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
