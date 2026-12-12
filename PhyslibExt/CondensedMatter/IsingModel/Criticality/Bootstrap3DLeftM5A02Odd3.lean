/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A02Core

/-!
# Mixed Odd Chunk 3 for `[0.509,0.5105]x[1.17,1.18]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..5]` for `m5a_02` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_02_od4_0 :
    m5a_02_odBoxOk 4
      ⟨40, 41, 8, 35, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_1 :
    m5a_02_odBoxOk 4
      ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_2 :
    m5a_02_odBoxOk 4
      ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_3 :
    m5a_02_odBoxOk 4
      ⟨43, 44, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_4 :
    m5a_02_odBoxOk 4
      ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_5 :
    m5a_02_odBoxOk 4
      ⟨89, 90, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_6 :
    m5a_02_odBoxOk 4
      ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_7 :
    m5a_02_odBoxOk 4
      ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_8 :
    m5a_02_odBoxOk 4
      ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_9 :
    m5a_02_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_10 :
    m5a_02_odBoxOk 4
      ⟨94, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_11 :
    m5a_02_odBoxOk 4
      ⟨95, 96, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_12 :
    m5a_02_odBoxOk 4
      ⟨48, 49, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_13 :
    m5a_02_odBoxOk 4
      ⟨49, 50, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_14 :
    m5a_02_odBoxOk 4
      ⟨50, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_15 :
    m5a_02_odBoxOk 4
      ⟨51, 52, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_16 :
    m5a_02_odBoxOk 4
      ⟨52, 53, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_17 :
    m5a_02_odBoxOk 4
      ⟨53, 55, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_18 :
    m5a_02_odBoxOk 4
      ⟨55, 57, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_19 :
    m5a_02_odBoxOk 4
      ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_20 :
    m5a_02_odBoxOk 4
      ⟨59, 61, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_21 :
    m5a_02_odBoxOk 4
      ⟨61, 63, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_22 :
    m5a_02_odBoxOk 4
      ⟨63, 65, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_23 :
    m5a_02_odBoxOk 4
      ⟨65, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_24 :
    m5a_02_odBoxOk 4
      ⟨69, 73, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_25 :
    m5a_02_odBoxOk 4
      ⟨73, 77, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_26 :
    m5a_02_odBoxOk 4
      ⟨77, 81, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_27 :
    m5a_02_odBoxOk 4
      ⟨81, 85, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_28 :
    m5a_02_odBoxOk 4
      ⟨85, 89, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_29 :
    m5a_02_odBoxOk 4
      ⟨89, 93, 8, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_30 :
    m5a_02_odBoxOk 4
      ⟨93, 101, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_31 :
    m5a_02_odBoxOk 4
      ⟨101, 109, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_32 :
    m5a_02_odBoxOk 4
      ⟨109, 117, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_33 :
    m5a_02_odBoxOk 4
      ⟨117, 125, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_34 :
    m5a_02_odBoxOk 4
      ⟨125, 133, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_35 :
    m5a_02_odBoxOk 4
      ⟨133, 141, 8, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_36 :
    m5a_02_odBoxOk 4
      ⟨141, 149, 8, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_37 :
    m5a_02_odBoxOk 4
      ⟨149, 157, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_38 :
    m5a_02_odBoxOk 4
      ⟨157, 173, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_39 :
    m5a_02_odBoxOk 4
      ⟨173, 189, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_40 :
    m5a_02_odBoxOk 4
      ⟨189, 205, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_41 :
    m5a_02_odBoxOk 4
      ⟨205, 221, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_42 :
    m5a_02_odBoxOk 4
      ⟨221, 237, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_43 :
    m5a_02_odBoxOk 4
      ⟨237, 253, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_44 :
    m5a_02_odBoxOk 4
      ⟨253, 269, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_45 :
    m5a_02_odBoxOk 4
      ⟨269, 285, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_46 :
    m5a_02_odBoxOk 4
      ⟨285, 301, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od4_47 :
    m5a_02_odBoxOk 4
      ⟨301, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_02_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_02_pPos m5a_02_pNeg m5a_02_pPosCol m5a_02_pNegCol
      1018 1021 2340 2360 2000 4
      40 1 5 1 m5a_02_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od4_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_02_od5_0 :
    m5a_02_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_1 :
    m5a_02_odBoxOk 5
      ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_2 :
    m5a_02_odBoxOk 5
      ⟨50, 51, 8, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_3 :
    m5a_02_odBoxOk 5
      ⟨51, 52, 8, 34, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_4 :
    m5a_02_odBoxOk 5
      ⟨104, 105, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_5 :
    m5a_02_odBoxOk 5
      ⟨105, 106, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_6 :
    m5a_02_odBoxOk 5
      ⟨106, 107, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_7 :
    m5a_02_odBoxOk 5
      ⟨107, 108, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_8 :
    m5a_02_odBoxOk 5
      ⟨54, 55, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_9 :
    m5a_02_odBoxOk 5
      ⟨55, 56, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_10 :
    m5a_02_odBoxOk 5
      ⟨56, 57, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_11 :
    m5a_02_odBoxOk 5
      ⟨57, 58, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_12 :
    m5a_02_odBoxOk 5
      ⟨29, 30, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_13 :
    m5a_02_odBoxOk 5
      ⟨30, 31, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_14 :
    m5a_02_odBoxOk 5
      ⟨31, 32, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_15 :
    m5a_02_odBoxOk 5
      ⟨32, 33, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_16 :
    m5a_02_odBoxOk 5
      ⟨33, 34, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_17 :
    m5a_02_odBoxOk 5
      ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_18 :
    m5a_02_odBoxOk 5
      ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_19 :
    m5a_02_odBoxOk 5
      ⟨18, 19, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_20 :
    m5a_02_odBoxOk 5
      ⟨19, 20, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_21 :
    m5a_02_odBoxOk 5
      ⟨20, 21, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_22 :
    m5a_02_odBoxOk 5
      ⟨21, 22, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_23 :
    m5a_02_odBoxOk 5
      ⟨22, 23, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_24 :
    m5a_02_odBoxOk 5
      ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_25 :
    m5a_02_odBoxOk 5
      ⟨12, 13, 1, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_26 :
    m5a_02_odBoxOk 5
      ⟨13, 14, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_27 :
    m5a_02_odBoxOk 5
      ⟨14, 15, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_28 :
    m5a_02_odBoxOk 5
      ⟨15, 16, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_29 :
    m5a_02_odBoxOk 5
      ⟨16, 17, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_30 :
    m5a_02_odBoxOk 5
      ⟨17, 18, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_31 :
    m5a_02_odBoxOk 5
      ⟨18, 20, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_32 :
    m5a_02_odBoxOk 5
      ⟨20, 22, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_33 :
    m5a_02_odBoxOk 5
      ⟨22, 24, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_34 :
    m5a_02_odBoxOk 5
      ⟨24, 26, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_35 :
    m5a_02_odBoxOk 5
      ⟨26, 28, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_36 :
    m5a_02_odBoxOk 5
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_37 :
    m5a_02_odBoxOk 5
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_38 :
    m5a_02_odBoxOk 5
      ⟨32, 36, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_02_od5_39 :
    m5a_02_odBoxOk 5
      ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m5a_02_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_02_pPos m5a_02_pNeg m5a_02_pPosCol m5a_02_pNegCol
      1018 1021 2340 2360 2000 5
      40 1 6 1 m5a_02_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_02_od5_39 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
