/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo39Core

/-!
# Mixed Odd Chunk 2 for `[0.508,0.509]x[1.2325,1.24]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..4]` for `m4lo_39` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_39_od3_0 :
    m4lo_39_odBoxOk 3
      ⟨64, 65, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_1 :
    m4lo_39_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_2 :
    m4lo_39_odBoxOk 3
      ⟨66, 67, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_3 :
    m4lo_39_odBoxOk 3
      ⟨67, 68, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_4 :
    m4lo_39_odBoxOk 3
      ⟨68, 69, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_5 :
    m4lo_39_odBoxOk 3
      ⟨69, 70, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_6 :
    m4lo_39_odBoxOk 3
      ⟨70, 71, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_7 :
    m4lo_39_odBoxOk 3
      ⟨71, 72, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_8 :
    m4lo_39_odBoxOk 3
      ⟨72, 73, 16, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_9 :
    m4lo_39_odBoxOk 3
      ⟨73, 74, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_10 :
    m4lo_39_odBoxOk 3
      ⟨74, 75, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_11 :
    m4lo_39_odBoxOk 3
      ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_12 :
    m4lo_39_odBoxOk 3
      ⟨76, 77, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_13 :
    m4lo_39_odBoxOk 3
      ⟨77, 78, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_14 :
    m4lo_39_odBoxOk 3
      ⟨78, 79, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_15 :
    m4lo_39_odBoxOk 3
      ⟨79, 80, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_16 :
    m4lo_39_odBoxOk 3
      ⟨80, 81, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_17 :
    m4lo_39_odBoxOk 3
      ⟨81, 82, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_18 :
    m4lo_39_odBoxOk 3
      ⟨41, 42, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_19 :
    m4lo_39_odBoxOk 3
      ⟨42, 43, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_20 :
    m4lo_39_odBoxOk 3
      ⟨43, 44, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_21 :
    m4lo_39_odBoxOk 3
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_22 :
    m4lo_39_odBoxOk 3
      ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_23 :
    m4lo_39_odBoxOk 3
      ⟨46, 47, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_24 :
    m4lo_39_odBoxOk 3
      ⟨47, 49, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_25 :
    m4lo_39_odBoxOk 3
      ⟨49, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_26 :
    m4lo_39_odBoxOk 3
      ⟨51, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_27 :
    m4lo_39_odBoxOk 3
      ⟨53, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_28 :
    m4lo_39_odBoxOk 3
      ⟨55, 57, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_29 :
    m4lo_39_odBoxOk 3
      ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_30 :
    m4lo_39_odBoxOk 3
      ⟨59, 63, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_31 :
    m4lo_39_odBoxOk 3
      ⟨63, 67, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_32 :
    m4lo_39_odBoxOk 3
      ⟨67, 71, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_33 :
    m4lo_39_odBoxOk 3
      ⟨71, 75, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_34 :
    m4lo_39_odBoxOk 3
      ⟨75, 79, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_35 :
    m4lo_39_odBoxOk 3
      ⟨79, 87, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_36 :
    m4lo_39_odBoxOk 3
      ⟨87, 95, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_37 :
    m4lo_39_odBoxOk 3
      ⟨95, 103, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_38 :
    m4lo_39_odBoxOk 3
      ⟨103, 111, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_39 :
    m4lo_39_odBoxOk 3
      ⟨111, 119, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_40 :
    m4lo_39_odBoxOk 3
      ⟨119, 127, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_41 :
    m4lo_39_odBoxOk 3
      ⟨127, 143, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_42 :
    m4lo_39_odBoxOk 3
      ⟨143, 159, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_43 :
    m4lo_39_odBoxOk 3
      ⟨159, 175, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_44 :
    m4lo_39_odBoxOk 3
      ⟨175, 191, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_45 :
    m4lo_39_odBoxOk 3
      ⟨191, 207, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_46 :
    m4lo_39_odBoxOk 3
      ⟨207, 223, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_47 :
    m4lo_39_odBoxOk 3
      ⟨223, 255, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_48 :
    m4lo_39_odBoxOk 3
      ⟨255, 287, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_49 :
    m4lo_39_odBoxOk 3
      ⟨287, 319, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od3_50 :
    m4lo_39_odBoxOk 3
      ⟨319, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_39_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_39_pPos m4lo_39_pNeg m4lo_39_pPosCol m4lo_39_pNegCol
      1016 1018 2465 2480 2000 3
      40 1 4 1 m4lo_39_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od3_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_39_od4_0 :
    m4lo_39_odBoxOk 4
      ⟨40, 41, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_1 :
    m4lo_39_odBoxOk 4
      ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_2 :
    m4lo_39_odBoxOk 4
      ⟨42, 43, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_3 :
    m4lo_39_odBoxOk 4
      ⟨43, 44, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_4 :
    m4lo_39_odBoxOk 4
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_5 :
    m4lo_39_odBoxOk 4
      ⟨45, 46, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_6 :
    m4lo_39_odBoxOk 4
      ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_7 :
    m4lo_39_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_8 :
    m4lo_39_odBoxOk 4
      ⟨94, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_9 :
    m4lo_39_odBoxOk 4
      ⟨95, 96, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_10 :
    m4lo_39_odBoxOk 4
      ⟨96, 97, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_11 :
    m4lo_39_odBoxOk 4
      ⟨97, 98, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_12 :
    m4lo_39_odBoxOk 4
      ⟨98, 99, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_13 :
    m4lo_39_odBoxOk 4
      ⟨99, 100, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_14 :
    m4lo_39_odBoxOk 4
      ⟨50, 51, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_15 :
    m4lo_39_odBoxOk 4
      ⟨51, 52, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_16 :
    m4lo_39_odBoxOk 4
      ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_17 :
    m4lo_39_odBoxOk 4
      ⟨53, 54, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_18 :
    m4lo_39_odBoxOk 4
      ⟨27, 28, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_19 :
    m4lo_39_odBoxOk 4
      ⟨28, 29, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_20 :
    m4lo_39_odBoxOk 4
      ⟨29, 30, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_21 :
    m4lo_39_odBoxOk 4
      ⟨30, 31, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_22 :
    m4lo_39_odBoxOk 4
      ⟨31, 32, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_23 :
    m4lo_39_odBoxOk 4
      ⟨32, 33, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_24 :
    m4lo_39_odBoxOk 4
      ⟨33, 35, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_25 :
    m4lo_39_odBoxOk 4
      ⟨35, 37, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_26 :
    m4lo_39_odBoxOk 4
      ⟨37, 39, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_27 :
    m4lo_39_odBoxOk 4
      ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_28 :
    m4lo_39_odBoxOk 4
      ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_29 :
    m4lo_39_odBoxOk 4
      ⟨43, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_30 :
    m4lo_39_odBoxOk 4
      ⟨45, 47, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_31 :
    m4lo_39_odBoxOk 4
      ⟨47, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_32 :
    m4lo_39_odBoxOk 4
      ⟨49, 53, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_33 :
    m4lo_39_odBoxOk 4
      ⟨53, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_34 :
    m4lo_39_odBoxOk 4
      ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_35 :
    m4lo_39_odBoxOk 4
      ⟨61, 65, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_36 :
    m4lo_39_odBoxOk 4
      ⟨65, 69, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_37 :
    m4lo_39_odBoxOk 4
      ⟨69, 73, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_38 :
    m4lo_39_odBoxOk 4
      ⟨73, 77, 4, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_39 :
    m4lo_39_odBoxOk 4
      ⟨77, 81, 4, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_40 :
    m4lo_39_odBoxOk 4
      ⟨81, 85, 4, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_41 :
    m4lo_39_odBoxOk 4
      ⟨85, 93, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_42 :
    m4lo_39_odBoxOk 4
      ⟨93, 101, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_43 :
    m4lo_39_odBoxOk 4
      ⟨101, 109, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_44 :
    m4lo_39_odBoxOk 4
      ⟨109, 117, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_45 :
    m4lo_39_odBoxOk 4
      ⟨117, 125, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_46 :
    m4lo_39_odBoxOk 4
      ⟨125, 133, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_47 :
    m4lo_39_odBoxOk 4
      ⟨133, 141, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_48 :
    m4lo_39_odBoxOk 4
      ⟨141, 149, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_39_od4_49 :
    m4lo_39_odBoxOk 4
      ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_39_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_39_pPos m4lo_39_pNeg m4lo_39_pPosCol m4lo_39_pNegCol
      1016 1018 2465 2480 2000 4
      40 1 5 1 m4lo_39_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_39_od4_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
