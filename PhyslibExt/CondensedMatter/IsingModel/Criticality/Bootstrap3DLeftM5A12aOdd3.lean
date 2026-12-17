/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A12aCore

/-!
# Mixed Odd Chunk 3 for `[0.5105,0.512]x[1.18,1.185]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..6]` for `m5a_12a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_12a_od4_0 :
    m5a_12a_odBoxOk 4
      ⟨40, 41, 8, 35, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_1 :
    m5a_12a_odBoxOk 4
      ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_2 :
    m5a_12a_odBoxOk 4
      ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_3 :
    m5a_12a_odBoxOk 4
      ⟨43, 44, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_4 :
    m5a_12a_odBoxOk 4
      ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_5 :
    m5a_12a_odBoxOk 4
      ⟨89, 90, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_6 :
    m5a_12a_odBoxOk 4
      ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_7 :
    m5a_12a_odBoxOk 4
      ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_8 :
    m5a_12a_odBoxOk 4
      ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_9 :
    m5a_12a_odBoxOk 4
      ⟨93, 94, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_10 :
    m5a_12a_odBoxOk 4
      ⟨94, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_11 :
    m5a_12a_odBoxOk 4
      ⟨95, 96, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_12 :
    m5a_12a_odBoxOk 4
      ⟨96, 97, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_13 :
    m5a_12a_odBoxOk 4
      ⟨97, 99, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_14 :
    m5a_12a_odBoxOk 4
      ⟨99, 101, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_15 :
    m5a_12a_odBoxOk 4
      ⟨101, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_16 :
    m5a_12a_odBoxOk 4
      ⟨103, 105, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_17 :
    m5a_12a_odBoxOk 4
      ⟨105, 107, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_18 :
    m5a_12a_odBoxOk 4
      ⟨107, 111, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_19 :
    m5a_12a_odBoxOk 4
      ⟨111, 115, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_20 :
    m5a_12a_odBoxOk 4
      ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_21 :
    m5a_12a_odBoxOk 4
      ⟨119, 123, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_22 :
    m5a_12a_odBoxOk 4
      ⟨123, 127, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_23 :
    m5a_12a_odBoxOk 4
      ⟨127, 131, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_24 :
    m5a_12a_odBoxOk 4
      ⟨131, 139, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_25 :
    m5a_12a_odBoxOk 4
      ⟨139, 147, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_26 :
    m5a_12a_odBoxOk 4
      ⟨147, 155, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_27 :
    m5a_12a_odBoxOk 4
      ⟨155, 163, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_28 :
    m5a_12a_odBoxOk 4
      ⟨163, 171, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_29 :
    m5a_12a_odBoxOk 4
      ⟨171, 179, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_30 :
    m5a_12a_odBoxOk 4
      ⟨179, 187, 16, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_31 :
    m5a_12a_odBoxOk 4
      ⟨187, 203, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_32 :
    m5a_12a_odBoxOk 4
      ⟨203, 219, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_33 :
    m5a_12a_odBoxOk 4
      ⟨219, 235, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_34 :
    m5a_12a_odBoxOk 4
      ⟨235, 251, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_35 :
    m5a_12a_odBoxOk 4
      ⟨251, 267, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_36 :
    m5a_12a_odBoxOk 4
      ⟨267, 283, 16, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_37 :
    m5a_12a_odBoxOk 4
      ⟨283, 299, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_38 :
    m5a_12a_odBoxOk 4
      ⟨299, 315, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_39 :
    m5a_12a_odBoxOk 4
      ⟨315, 347, 16, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_40 :
    m5a_12a_odBoxOk 4
      ⟨347, 379, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_41 :
    m5a_12a_odBoxOk 4
      ⟨379, 411, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_42 :
    m5a_12a_odBoxOk 4
      ⟨411, 443, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_43 :
    m5a_12a_odBoxOk 4
      ⟨443, 475, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_44 :
    m5a_12a_odBoxOk 4
      ⟨475, 507, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_45 :
    m5a_12a_odBoxOk 4
      ⟨507, 539, 16, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_46 :
    m5a_12a_odBoxOk 4
      ⟨539, 571, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_47 :
    m5a_12a_odBoxOk 4
      ⟨571, 603, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od4_48 :
    m5a_12a_odBoxOk 4
      ⟨603, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 4
      40 1 5 1 m5a_12a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od4_48 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od5_0 :
    m5a_12a_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_1 :
    m5a_12a_odBoxOk 5
      ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_2 :
    m5a_12a_odBoxOk 5
      ⟨50, 51, 8, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_3 :
    m5a_12a_odBoxOk 5
      ⟨51, 52, 8, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_4 :
    m5a_12a_odBoxOk 5
      ⟨104, 105, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_5 :
    m5a_12a_odBoxOk 5
      ⟨105, 106, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_6 :
    m5a_12a_odBoxOk 5
      ⟨106, 107, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_7 :
    m5a_12a_odBoxOk 5
      ⟨107, 109, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_8 :
    m5a_12a_odBoxOk 5
      ⟨109, 111, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_9 :
    m5a_12a_odBoxOk 5
      ⟨111, 113, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_10 :
    m5a_12a_odBoxOk 5
      ⟨113, 115, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_11 :
    m5a_12a_odBoxOk 5
      ⟨115, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_12 :
    m5a_12a_odBoxOk 5
      ⟨117, 121, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_13 :
    m5a_12a_odBoxOk 5
      ⟨121, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_14 :
    m5a_12a_odBoxOk 5
      ⟨125, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_15 :
    m5a_12a_odBoxOk 5
      ⟨129, 133, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_16 :
    m5a_12a_odBoxOk 5
      ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_17 :
    m5a_12a_odBoxOk 5
      ⟨137, 141, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_18 :
    m5a_12a_odBoxOk 5
      ⟨141, 145, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_19 :
    m5a_12a_odBoxOk 5
      ⟨145, 153, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_20 :
    m5a_12a_odBoxOk 5
      ⟨153, 161, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_21 :
    m5a_12a_odBoxOk 5
      ⟨161, 169, 16, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_22 :
    m5a_12a_odBoxOk 5
      ⟨169, 177, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_23 :
    m5a_12a_odBoxOk 5
      ⟨177, 185, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_24 :
    m5a_12a_odBoxOk 5
      ⟨185, 193, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_25 :
    m5a_12a_odBoxOk 5
      ⟨193, 209, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_26 :
    m5a_12a_odBoxOk 5
      ⟨209, 225, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_27 :
    m5a_12a_odBoxOk 5
      ⟨225, 241, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_28 :
    m5a_12a_odBoxOk 5
      ⟨241, 257, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_29 :
    m5a_12a_odBoxOk 5
      ⟨257, 273, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_30 :
    m5a_12a_odBoxOk 5
      ⟨273, 289, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_31 :
    m5a_12a_odBoxOk 5
      ⟨289, 321, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_32 :
    m5a_12a_odBoxOk 5
      ⟨321, 353, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_33 :
    m5a_12a_odBoxOk 5
      ⟨353, 385, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_34 :
    m5a_12a_odBoxOk 5
      ⟨385, 417, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_35 :
    m5a_12a_odBoxOk 5
      ⟨417, 449, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_36 :
    m5a_12a_odBoxOk 5
      ⟨449, 481, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_37 :
    m5a_12a_odBoxOk 5
      ⟨481, 545, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_38 :
    m5a_12a_odBoxOk 5
      ⟨545, 609, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od5_39 :
    m5a_12a_odBoxOk 5
      ⟨609, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 5
      40 1 6 1 m5a_12a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od5_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_12a_od6_0 :
    m5a_12a_odBoxOk 6
      ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_1 :
    m5a_12a_odBoxOk 6
      ⟨114, 115, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_2 :
    m5a_12a_odBoxOk 6
      ⟨115, 116, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_3 :
    m5a_12a_odBoxOk 6
      ⟨116, 117, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_4 :
    m5a_12a_odBoxOk 6
      ⟨117, 118, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_5 :
    m5a_12a_odBoxOk 6
      ⟨118, 119, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_6 :
    m5a_12a_odBoxOk 6
      ⟨119, 120, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_7 :
    m5a_12a_odBoxOk 6
      ⟨120, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_8 :
    m5a_12a_odBoxOk 6
      ⟨121, 123, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_9 :
    m5a_12a_odBoxOk 6
      ⟨123, 125, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_10 :
    m5a_12a_odBoxOk 6
      ⟨125, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_11 :
    m5a_12a_odBoxOk 6
      ⟨127, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_12 :
    m5a_12a_odBoxOk 6
      ⟨131, 135, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_13 :
    m5a_12a_odBoxOk 6
      ⟨135, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_14 :
    m5a_12a_odBoxOk 6
      ⟨139, 143, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_15 :
    m5a_12a_odBoxOk 6
      ⟨143, 147, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_16 :
    m5a_12a_odBoxOk 6
      ⟨147, 155, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_17 :
    m5a_12a_odBoxOk 6
      ⟨155, 163, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_18 :
    m5a_12a_odBoxOk 6
      ⟨163, 171, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_19 :
    m5a_12a_odBoxOk 6
      ⟨171, 179, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_20 :
    m5a_12a_odBoxOk 6
      ⟨179, 187, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_21 :
    m5a_12a_odBoxOk 6
      ⟨187, 195, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_22 :
    m5a_12a_odBoxOk 6
      ⟨195, 203, 16, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_23 :
    m5a_12a_odBoxOk 6
      ⟨203, 219, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_24 :
    m5a_12a_odBoxOk 6
      ⟨219, 235, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_25 :
    m5a_12a_odBoxOk 6
      ⟨235, 251, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_26 :
    m5a_12a_odBoxOk 6
      ⟨251, 267, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_27 :
    m5a_12a_odBoxOk 6
      ⟨267, 283, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_28 :
    m5a_12a_odBoxOk 6
      ⟨283, 299, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_29 :
    m5a_12a_odBoxOk 6
      ⟨299, 315, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_30 :
    m5a_12a_odBoxOk 6
      ⟨315, 331, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_31 :
    m5a_12a_odBoxOk 6
      ⟨331, 363, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_32 :
    m5a_12a_odBoxOk 6
      ⟨363, 395, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_33 :
    m5a_12a_odBoxOk 6
      ⟨395, 427, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_34 :
    m5a_12a_odBoxOk 6
      ⟨427, 459, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_35 :
    m5a_12a_odBoxOk 6
      ⟨459, 491, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_36 :
    m5a_12a_odBoxOk 6
      ⟨491, 523, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_37 :
    m5a_12a_odBoxOk 6
      ⟨523, 555, 16, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_38 :
    m5a_12a_odBoxOk 6
      ⟨555, 587, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_12a_od6_39 :
    m5a_12a_odBoxOk 6
      ⟨587, 640, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_12a_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_12a_pPos m5a_12a_pNeg m5a_12a_pPosCol m5a_12a_pNegCol
      1021 1024 2360 2370 2000 6
      40 1 7 1 m5a_12a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_12a_od6_39 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
