/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aCore

/-!
# Mixed Odd Chunk 2 for `[0.507,0.5075]x[1.2625,1.26625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..4]` for `m4hi_05a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_05a_od3_0 :
    m4hi_05a_odBoxOk 3
      ⟨64, 65, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_1 :
    m4hi_05a_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_2 :
    m4hi_05a_odBoxOk 3
      ⟨66, 67, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_3 :
    m4hi_05a_odBoxOk 3
      ⟨67, 68, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_4 :
    m4hi_05a_odBoxOk 3
      ⟨68, 69, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_5 :
    m4hi_05a_odBoxOk 3
      ⟨69, 70, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_6 :
    m4hi_05a_odBoxOk 3
      ⟨70, 71, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_7 :
    m4hi_05a_odBoxOk 3
      ⟨71, 72, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_8 :
    m4hi_05a_odBoxOk 3
      ⟨72, 73, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_9 :
    m4hi_05a_odBoxOk 3
      ⟨73, 74, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_10 :
    m4hi_05a_odBoxOk 3
      ⟨74, 75, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_11 :
    m4hi_05a_odBoxOk 3
      ⟨75, 76, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_12 :
    m4hi_05a_odBoxOk 3
      ⟨76, 77, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_13 :
    m4hi_05a_odBoxOk 3
      ⟨77, 78, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_14 :
    m4hi_05a_odBoxOk 3
      ⟨78, 79, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_15 :
    m4hi_05a_odBoxOk 3
      ⟨79, 80, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_16 :
    m4hi_05a_odBoxOk 3
      ⟨80, 81, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_17 :
    m4hi_05a_odBoxOk 3
      ⟨81, 82, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_18 :
    m4hi_05a_odBoxOk 3
      ⟨82, 83, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_19 :
    m4hi_05a_odBoxOk 3
      ⟨83, 85, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_20 :
    m4hi_05a_odBoxOk 3
      ⟨85, 87, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_21 :
    m4hi_05a_odBoxOk 3
      ⟨87, 89, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_22 :
    m4hi_05a_odBoxOk 3
      ⟨89, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_23 :
    m4hi_05a_odBoxOk 3
      ⟨91, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_24 :
    m4hi_05a_odBoxOk 3
      ⟨93, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_25 :
    m4hi_05a_odBoxOk 3
      ⟨95, 99, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_26 :
    m4hi_05a_odBoxOk 3
      ⟨99, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_27 :
    m4hi_05a_odBoxOk 3
      ⟨103, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_28 :
    m4hi_05a_odBoxOk 3
      ⟨107, 111, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_29 :
    m4hi_05a_odBoxOk 3
      ⟨111, 115, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_30 :
    m4hi_05a_odBoxOk 3
      ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_31 :
    m4hi_05a_odBoxOk 3
      ⟨119, 127, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_32 :
    m4hi_05a_odBoxOk 3
      ⟨127, 135, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_33 :
    m4hi_05a_odBoxOk 3
      ⟨135, 143, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_34 :
    m4hi_05a_odBoxOk 3
      ⟨143, 151, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_35 :
    m4hi_05a_odBoxOk 3
      ⟨151, 159, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_36 :
    m4hi_05a_odBoxOk 3
      ⟨159, 175, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_37 :
    m4hi_05a_odBoxOk 3
      ⟨175, 191, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_38 :
    m4hi_05a_odBoxOk 3
      ⟨191, 207, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_39 :
    m4hi_05a_odBoxOk 3
      ⟨207, 223, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_40 :
    m4hi_05a_odBoxOk 3
      ⟨223, 239, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_41 :
    m4hi_05a_odBoxOk 3
      ⟨239, 271, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_42 :
    m4hi_05a_odBoxOk 3
      ⟨271, 303, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_43 :
    m4hi_05a_odBoxOk 3
      ⟨303, 335, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_44 :
    m4hi_05a_odBoxOk 3
      ⟨335, 367, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_45 :
    m4hi_05a_odBoxOk 3
      ⟨367, 399, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_46 :
    m4hi_05a_odBoxOk 3
      ⟨399, 431, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_47 :
    m4hi_05a_odBoxOk 3
      ⟨431, 495, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_48 :
    m4hi_05a_odBoxOk 3
      ⟨495, 559, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_49 :
    m4hi_05a_odBoxOk 3
      ⟨559, 623, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od3_50 :
    m4hi_05a_odBoxOk 3
      ⟨623, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_05a_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 3
      40 1 4 1 m4hi_05a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od3_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od4_0 :
    m4hi_05a_odBoxOk 4
      ⟨40, 41, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_1 :
    m4hi_05a_odBoxOk 4
      ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_2 :
    m4hi_05a_odBoxOk 4
      ⟨42, 43, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_3 :
    m4hi_05a_odBoxOk 4
      ⟨43, 44, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_4 :
    m4hi_05a_odBoxOk 4
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_5 :
    m4hi_05a_odBoxOk 4
      ⟨45, 46, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_6 :
    m4hi_05a_odBoxOk 4
      ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_7 :
    m4hi_05a_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_8 :
    m4hi_05a_odBoxOk 4
      ⟨94, 95, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_9 :
    m4hi_05a_odBoxOk 4
      ⟨95, 96, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_10 :
    m4hi_05a_odBoxOk 4
      ⟨96, 97, 16, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_11 :
    m4hi_05a_odBoxOk 4
      ⟨194, 195, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_12 :
    m4hi_05a_odBoxOk 4
      ⟨195, 197, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_13 :
    m4hi_05a_odBoxOk 4
      ⟨197, 199, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_14 :
    m4hi_05a_odBoxOk 4
      ⟨199, 201, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_15 :
    m4hi_05a_odBoxOk 4
      ⟨201, 203, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_16 :
    m4hi_05a_odBoxOk 4
      ⟨203, 207, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_17 :
    m4hi_05a_odBoxOk 4
      ⟨207, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_18 :
    m4hi_05a_odBoxOk 4
      ⟨211, 215, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_19 :
    m4hi_05a_odBoxOk 4
      ⟨215, 219, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_20 :
    m4hi_05a_odBoxOk 4
      ⟨219, 227, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_21 :
    m4hi_05a_odBoxOk 4
      ⟨227, 235, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_22 :
    m4hi_05a_odBoxOk 4
      ⟨235, 243, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_23 :
    m4hi_05a_odBoxOk 4
      ⟨243, 251, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_24 :
    m4hi_05a_odBoxOk 4
      ⟨251, 259, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_25 :
    m4hi_05a_odBoxOk 4
      ⟨259, 267, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_26 :
    m4hi_05a_odBoxOk 4
      ⟨267, 283, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_27 :
    m4hi_05a_odBoxOk 4
      ⟨283, 299, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_28 :
    m4hi_05a_odBoxOk 4
      ⟨299, 315, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_29 :
    m4hi_05a_odBoxOk 4
      ⟨315, 331, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_30 :
    m4hi_05a_odBoxOk 4
      ⟨331, 347, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_31 :
    m4hi_05a_odBoxOk 4
      ⟨347, 363, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_32 :
    m4hi_05a_odBoxOk 4
      ⟨363, 379, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_33 :
    m4hi_05a_odBoxOk 4
      ⟨379, 395, 32, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_34 :
    m4hi_05a_odBoxOk 4
      ⟨395, 427, 32, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_35 :
    m4hi_05a_odBoxOk 4
      ⟨427, 459, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_36 :
    m4hi_05a_odBoxOk 4
      ⟨459, 491, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_37 :
    m4hi_05a_odBoxOk 4
      ⟨491, 523, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_38 :
    m4hi_05a_odBoxOk 4
      ⟨523, 555, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_39 :
    m4hi_05a_odBoxOk 4
      ⟨555, 587, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_40 :
    m4hi_05a_odBoxOk 4
      ⟨587, 619, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_41 :
    m4hi_05a_odBoxOk 4
      ⟨619, 651, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_42 :
    m4hi_05a_odBoxOk 4
      ⟨651, 683, 32, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_43 :
    m4hi_05a_odBoxOk 4
      ⟨683, 747, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_44 :
    m4hi_05a_odBoxOk 4
      ⟨747, 811, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_45 :
    m4hi_05a_odBoxOk 4
      ⟨811, 875, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_46 :
    m4hi_05a_odBoxOk 4
      ⟨875, 939, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_47 :
    m4hi_05a_odBoxOk 4
      ⟨939, 1003, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_48 :
    m4hi_05a_odBoxOk 4
      ⟨1003, 1067, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_49 :
    m4hi_05a_odBoxOk 4
      ⟨1067, 1131, 32, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_50 :
    m4hi_05a_odBoxOk 4
      ⟨1131, 1195, 32, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od4_51 :
    m4hi_05a_odBoxOk 4
      ⟨1195, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_05a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 4
      40 1 5 1 m4hi_05a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od4_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
