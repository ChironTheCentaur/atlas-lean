/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11baCore

/-!
# Mixed Odd Chunk 3 for `[0.5085,0.509]x[1.26625,1.268125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..5]` for `m4hi_11ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11ba_od4_0 :
    m4hi_11ba_odBoxOk 4
      ⟨40, 41, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_1 :
    m4hi_11ba_odBoxOk 4
      ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_2 :
    m4hi_11ba_odBoxOk 4
      ⟨42, 43, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_3 :
    m4hi_11ba_odBoxOk 4
      ⟨43, 44, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_4 :
    m4hi_11ba_odBoxOk 4
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_5 :
    m4hi_11ba_odBoxOk 4
      ⟨45, 46, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_6 :
    m4hi_11ba_odBoxOk 4
      ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_7 :
    m4hi_11ba_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_8 :
    m4hi_11ba_odBoxOk 4
      ⟨94, 95, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_9 :
    m4hi_11ba_odBoxOk 4
      ⟨95, 96, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_10 :
    m4hi_11ba_odBoxOk 4
      ⟨192, 193, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_11 :
    m4hi_11ba_odBoxOk 4
      ⟨193, 194, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_12 :
    m4hi_11ba_odBoxOk 4
      ⟨194, 195, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_13 :
    m4hi_11ba_odBoxOk 4
      ⟨195, 196, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_14 :
    m4hi_11ba_odBoxOk 4
      ⟨196, 197, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_15 :
    m4hi_11ba_odBoxOk 4
      ⟨197, 199, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_16 :
    m4hi_11ba_odBoxOk 4
      ⟨199, 201, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_17 :
    m4hi_11ba_odBoxOk 4
      ⟨201, 203, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_18 :
    m4hi_11ba_odBoxOk 4
      ⟨203, 207, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_19 :
    m4hi_11ba_odBoxOk 4
      ⟨207, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_20 :
    m4hi_11ba_odBoxOk 4
      ⟨211, 215, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_21 :
    m4hi_11ba_odBoxOk 4
      ⟨215, 219, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_22 :
    m4hi_11ba_odBoxOk 4
      ⟨219, 227, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_23 :
    m4hi_11ba_odBoxOk 4
      ⟨227, 235, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_24 :
    m4hi_11ba_odBoxOk 4
      ⟨235, 243, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_25 :
    m4hi_11ba_odBoxOk 4
      ⟨243, 251, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_26 :
    m4hi_11ba_odBoxOk 4
      ⟨251, 259, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_27 :
    m4hi_11ba_odBoxOk 4
      ⟨259, 267, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_28 :
    m4hi_11ba_odBoxOk 4
      ⟨267, 283, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_29 :
    m4hi_11ba_odBoxOk 4
      ⟨283, 299, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_30 :
    m4hi_11ba_odBoxOk 4
      ⟨299, 315, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_31 :
    m4hi_11ba_odBoxOk 4
      ⟨315, 331, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_32 :
    m4hi_11ba_odBoxOk 4
      ⟨331, 347, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_33 :
    m4hi_11ba_odBoxOk 4
      ⟨347, 363, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_34 :
    m4hi_11ba_odBoxOk 4
      ⟨363, 379, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_35 :
    m4hi_11ba_odBoxOk 4
      ⟨379, 395, 32, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_36 :
    m4hi_11ba_odBoxOk 4
      ⟨395, 427, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_37 :
    m4hi_11ba_odBoxOk 4
      ⟨427, 459, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_38 :
    m4hi_11ba_odBoxOk 4
      ⟨459, 491, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_39 :
    m4hi_11ba_odBoxOk 4
      ⟨491, 523, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_40 :
    m4hi_11ba_odBoxOk 4
      ⟨523, 555, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_41 :
    m4hi_11ba_odBoxOk 4
      ⟨555, 587, 32, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_42 :
    m4hi_11ba_odBoxOk 4
      ⟨587, 619, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_43 :
    m4hi_11ba_odBoxOk 4
      ⟨619, 651, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_44 :
    m4hi_11ba_odBoxOk 4
      ⟨651, 683, 32, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_45 :
    m4hi_11ba_odBoxOk 4
      ⟨683, 747, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_46 :
    m4hi_11ba_odBoxOk 4
      ⟨747, 811, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_47 :
    m4hi_11ba_odBoxOk 4
      ⟨811, 875, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_48 :
    m4hi_11ba_odBoxOk 4
      ⟨875, 939, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_49 :
    m4hi_11ba_odBoxOk 4
      ⟨939, 1003, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_50 :
    m4hi_11ba_odBoxOk 4
      ⟨1003, 1067, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_51 :
    m4hi_11ba_odBoxOk 4
      ⟨1067, 1131, 32, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_52 :
    m4hi_11ba_odBoxOk 4
      ⟨1131, 1195, 32, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od4_53 :
    m4hi_11ba_odBoxOk 4
      ⟨1195, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11ba_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 4
      40 1 5 1 m4hi_11ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od4_53 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11ba_od5_0 :
    m4hi_11ba_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_1 :
    m4hi_11ba_odBoxOk 5
      ⟨49, 50, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_2 :
    m4hi_11ba_odBoxOk 5
      ⟨50, 51, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_3 :
    m4hi_11ba_odBoxOk 5
      ⟨51, 52, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_4 :
    m4hi_11ba_odBoxOk 5
      ⟨104, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_5 :
    m4hi_11ba_odBoxOk 5
      ⟨105, 107, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_6 :
    m4hi_11ba_odBoxOk 5
      ⟨107, 109, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_7 :
    m4hi_11ba_odBoxOk 5
      ⟨109, 111, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_8 :
    m4hi_11ba_odBoxOk 5
      ⟨111, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_9 :
    m4hi_11ba_odBoxOk 5
      ⟨113, 115, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_10 :
    m4hi_11ba_odBoxOk 5
      ⟨115, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_11 :
    m4hi_11ba_odBoxOk 5
      ⟨117, 121, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_12 :
    m4hi_11ba_odBoxOk 5
      ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_13 :
    m4hi_11ba_odBoxOk 5
      ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_14 :
    m4hi_11ba_odBoxOk 5
      ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_15 :
    m4hi_11ba_odBoxOk 5
      ⟨133, 137, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_16 :
    m4hi_11ba_odBoxOk 5
      ⟨137, 145, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_17 :
    m4hi_11ba_odBoxOk 5
      ⟨145, 153, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_18 :
    m4hi_11ba_odBoxOk 5
      ⟨153, 161, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_19 :
    m4hi_11ba_odBoxOk 5
      ⟨161, 169, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_20 :
    m4hi_11ba_odBoxOk 5
      ⟨169, 177, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_21 :
    m4hi_11ba_odBoxOk 5
      ⟨177, 193, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_22 :
    m4hi_11ba_odBoxOk 5
      ⟨193, 209, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_23 :
    m4hi_11ba_odBoxOk 5
      ⟨209, 225, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_24 :
    m4hi_11ba_odBoxOk 5
      ⟨225, 241, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_25 :
    m4hi_11ba_odBoxOk 5
      ⟨241, 257, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_26 :
    m4hi_11ba_odBoxOk 5
      ⟨257, 289, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_27 :
    m4hi_11ba_odBoxOk 5
      ⟨289, 321, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_28 :
    m4hi_11ba_odBoxOk 5
      ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_29 :
    m4hi_11ba_odBoxOk 5
      ⟨353, 385, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_30 :
    m4hi_11ba_odBoxOk 5
      ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_31 :
    m4hi_11ba_odBoxOk 5
      ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_32 :
    m4hi_11ba_odBoxOk 5
      ⟨449, 513, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_33 :
    m4hi_11ba_odBoxOk 5
      ⟨513, 577, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11ba_od5_34 :
    m4hi_11ba_odBoxOk 5
      ⟨577, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11ba_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11ba_pPos m4hi_11ba_pNeg m4hi_11ba_pPosCol m4hi_11ba_pNegCol
      4068 4072 10130 10145 8000 5
      40 1 6 1 m4hi_11ba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11ba_od5_34 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
