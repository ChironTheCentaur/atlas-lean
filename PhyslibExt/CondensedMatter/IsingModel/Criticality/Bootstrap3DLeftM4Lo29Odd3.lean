/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo29Core

/-!
# Mixed Odd Chunk 3 for `[0.508,0.509]x[1.1575,1.165]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..8]` for `m4lo_29` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_29_od5_0 :
    m4lo_29_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_1 :
    m4lo_29_odBoxOk 5
      ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_2 :
    m4lo_29_odBoxOk 5
      ⟨100, 101, 16, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_3 :
    m4lo_29_odBoxOk 5
      ⟨101, 102, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_4 :
    m4lo_29_odBoxOk 5
      ⟨102, 103, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_5 :
    m4lo_29_odBoxOk 5
      ⟨103, 104, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_6 :
    m4lo_29_odBoxOk 5
      ⟨208, 209, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_7 :
    m4lo_29_odBoxOk 5
      ⟨209, 211, 32, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_8 :
    m4lo_29_odBoxOk 5
      ⟨211, 213, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_9 :
    m4lo_29_odBoxOk 5
      ⟨213, 215, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_10 :
    m4lo_29_odBoxOk 5
      ⟨215, 217, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_11 :
    m4lo_29_odBoxOk 5
      ⟨217, 221, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_12 :
    m4lo_29_odBoxOk 5
      ⟨221, 225, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_13 :
    m4lo_29_odBoxOk 5
      ⟨225, 229, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_14 :
    m4lo_29_odBoxOk 5
      ⟨229, 233, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_15 :
    m4lo_29_odBoxOk 5
      ⟨233, 241, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_16 :
    m4lo_29_odBoxOk 5
      ⟨241, 249, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_17 :
    m4lo_29_odBoxOk 5
      ⟨249, 257, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_18 :
    m4lo_29_odBoxOk 5
      ⟨257, 265, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_19 :
    m4lo_29_odBoxOk 5
      ⟨265, 273, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_20 :
    m4lo_29_odBoxOk 5
      ⟨273, 289, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_21 :
    m4lo_29_odBoxOk 5
      ⟨289, 305, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_22 :
    m4lo_29_odBoxOk 5
      ⟨305, 321, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_23 :
    m4lo_29_odBoxOk 5
      ⟨321, 337, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_24 :
    m4lo_29_odBoxOk 5
      ⟨337, 369, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_25 :
    m4lo_29_odBoxOk 5
      ⟨369, 401, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_26 :
    m4lo_29_odBoxOk 5
      ⟨401, 433, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_27 :
    m4lo_29_odBoxOk 5
      ⟨433, 465, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_28 :
    m4lo_29_odBoxOk 5
      ⟨465, 497, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_29 :
    m4lo_29_odBoxOk 5
      ⟨497, 561, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_30 :
    m4lo_29_odBoxOk 5
      ⟨561, 625, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_31 :
    m4lo_29_odBoxOk 5
      ⟨625, 689, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_32 :
    m4lo_29_odBoxOk 5
      ⟨689, 753, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_33 :
    m4lo_29_odBoxOk 5
      ⟨753, 817, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_34 :
    m4lo_29_odBoxOk 5
      ⟨817, 881, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_35 :
    m4lo_29_odBoxOk 5
      ⟨881, 1009, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_36 :
    m4lo_29_odBoxOk 5
      ⟨1009, 1137, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_37 :
    m4lo_29_odBoxOk 5
      ⟨1137, 1265, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od5_38 :
    m4lo_29_odBoxOk 5
      ⟨1265, 1280, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_29_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_29_pPos m4lo_29_pNeg m4lo_29_pPosCol m4lo_29_pNegCol
      1016 1018 2315 2330 2000 5
      40 1 6 1 m4lo_29_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od5_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_29_od6_0 :
    m4lo_29_odBoxOk 6
      ⟨56, 57, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_1 :
    m4lo_29_odBoxOk 6
      ⟨57, 58, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_2 :
    m4lo_29_odBoxOk 6
      ⟨58, 59, 8, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_3 :
    m4lo_29_odBoxOk 6
      ⟨118, 119, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_4 :
    m4lo_29_odBoxOk 6
      ⟨119, 121, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_5 :
    m4lo_29_odBoxOk 6
      ⟨121, 123, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_6 :
    m4lo_29_odBoxOk 6
      ⟨123, 125, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_7 :
    m4lo_29_odBoxOk 6
      ⟨125, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_8 :
    m4lo_29_odBoxOk 6
      ⟨127, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_9 :
    m4lo_29_odBoxOk 6
      ⟨131, 135, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_10 :
    m4lo_29_odBoxOk 6
      ⟨135, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_11 :
    m4lo_29_odBoxOk 6
      ⟨139, 143, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_12 :
    m4lo_29_odBoxOk 6
      ⟨143, 151, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_13 :
    m4lo_29_odBoxOk 6
      ⟨151, 159, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_14 :
    m4lo_29_odBoxOk 6
      ⟨159, 167, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_15 :
    m4lo_29_odBoxOk 6
      ⟨167, 175, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_16 :
    m4lo_29_odBoxOk 6
      ⟨175, 183, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_17 :
    m4lo_29_odBoxOk 6
      ⟨183, 191, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_18 :
    m4lo_29_odBoxOk 6
      ⟨191, 199, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_19 :
    m4lo_29_odBoxOk 6
      ⟨199, 215, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_20 :
    m4lo_29_odBoxOk 6
      ⟨215, 231, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_21 :
    m4lo_29_odBoxOk 6
      ⟨231, 247, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_22 :
    m4lo_29_odBoxOk 6
      ⟨247, 263, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_23 :
    m4lo_29_odBoxOk 6
      ⟨263, 279, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_24 :
    m4lo_29_odBoxOk 6
      ⟨279, 295, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_25 :
    m4lo_29_odBoxOk 6
      ⟨295, 311, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_26 :
    m4lo_29_odBoxOk 6
      ⟨311, 327, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_27 :
    m4lo_29_odBoxOk 6
      ⟨327, 343, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_28 :
    m4lo_29_odBoxOk 6
      ⟨343, 375, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_29 :
    m4lo_29_odBoxOk 6
      ⟨375, 407, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_30 :
    m4lo_29_odBoxOk 6
      ⟨407, 439, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_31 :
    m4lo_29_odBoxOk 6
      ⟨439, 471, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_32 :
    m4lo_29_odBoxOk 6
      ⟨471, 503, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_33 :
    m4lo_29_odBoxOk 6
      ⟨503, 535, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_34 :
    m4lo_29_odBoxOk 6
      ⟨535, 567, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_35 :
    m4lo_29_odBoxOk 6
      ⟨567, 599, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od6_36 :
    m4lo_29_odBoxOk 6
      ⟨599, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_29_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_29_pPos m4lo_29_pNeg m4lo_29_pPosCol m4lo_29_pNegCol
      1016 1018 2315 2330 2000 6
      40 1 7 1 m4lo_29_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od6_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_29_od7_0 :
    m4lo_29_odBoxOk 7
      ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_1 :
    m4lo_29_odBoxOk 7
      ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_2 :
    m4lo_29_odBoxOk 7
      ⟨68, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_3 :
    m4lo_29_odBoxOk 7
      ⟨69, 71, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_4 :
    m4lo_29_odBoxOk 7
      ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_5 :
    m4lo_29_odBoxOk 7
      ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_6 :
    m4lo_29_odBoxOk 7
      ⟨75, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_7 :
    m4lo_29_odBoxOk 7
      ⟨77, 81, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_8 :
    m4lo_29_odBoxOk 7
      ⟨81, 85, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_9 :
    m4lo_29_odBoxOk 7
      ⟨85, 89, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_10 :
    m4lo_29_odBoxOk 7
      ⟨89, 93, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_11 :
    m4lo_29_odBoxOk 7
      ⟨93, 101, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_12 :
    m4lo_29_odBoxOk 7
      ⟨101, 109, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_13 :
    m4lo_29_odBoxOk 7
      ⟨109, 117, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_14 :
    m4lo_29_odBoxOk 7
      ⟨117, 125, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_15 :
    m4lo_29_odBoxOk 7
      ⟨125, 133, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_16 :
    m4lo_29_odBoxOk 7
      ⟨133, 149, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_17 :
    m4lo_29_odBoxOk 7
      ⟨149, 165, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_18 :
    m4lo_29_odBoxOk 7
      ⟨165, 181, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_19 :
    m4lo_29_odBoxOk 7
      ⟨181, 197, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_20 :
    m4lo_29_odBoxOk 7
      ⟨197, 213, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_21 :
    m4lo_29_odBoxOk 7
      ⟨213, 229, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_22 :
    m4lo_29_odBoxOk 7
      ⟨229, 261, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_23 :
    m4lo_29_odBoxOk 7
      ⟨261, 293, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od7_24 :
    m4lo_29_odBoxOk 7
      ⟨293, 320, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_29_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_29_pPos m4lo_29_pNeg m4lo_29_pPosCol m4lo_29_pNegCol
      1016 1018 2315 2330 2000 7
      40 1 8 1 m4lo_29_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od7_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_29_od8_0 :
    m4lo_29_odBoxOk 8
      ⟨72, 73, 8, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_1 :
    m4lo_29_odBoxOk 8
      ⟨73, 74, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_2 :
    m4lo_29_odBoxOk 8
      ⟨74, 75, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_3 :
    m4lo_29_odBoxOk 8
      ⟨75, 76, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_4 :
    m4lo_29_odBoxOk 8
      ⟨76, 77, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_5 :
    m4lo_29_odBoxOk 8
      ⟨77, 78, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_6 :
    m4lo_29_odBoxOk 8
      ⟨39, 40, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_7 :
    m4lo_29_odBoxOk 8
      ⟨40, 41, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_8 :
    m4lo_29_odBoxOk 8
      ⟨41, 42, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_9 :
    m4lo_29_odBoxOk 8
      ⟨21, 22, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_10 :
    m4lo_29_odBoxOk 8
      ⟨22, 23, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_11 :
    m4lo_29_odBoxOk 8
      ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_12 :
    m4lo_29_odBoxOk 8
      ⟨24, 25, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_13 :
    m4lo_29_odBoxOk 8
      ⟨25, 26, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_14 :
    m4lo_29_odBoxOk 8
      ⟨26, 27, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_15 :
    m4lo_29_odBoxOk 8
      ⟨27, 29, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_16 :
    m4lo_29_odBoxOk 8
      ⟨29, 31, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_17 :
    m4lo_29_odBoxOk 8
      ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_18 :
    m4lo_29_odBoxOk 8
      ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_19 :
    m4lo_29_odBoxOk 8
      ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_20 :
    m4lo_29_odBoxOk 8
      ⟨37, 39, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_21 :
    m4lo_29_odBoxOk 8
      ⟨39, 41, 2, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_22 :
    m4lo_29_odBoxOk 8
      ⟨41, 43, 2, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_23 :
    m4lo_29_odBoxOk 8
      ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_24 :
    m4lo_29_odBoxOk 8
      ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_25 :
    m4lo_29_odBoxOk 8
      ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_26 :
    m4lo_29_odBoxOk 8
      ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_27 :
    m4lo_29_odBoxOk 8
      ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_28 :
    m4lo_29_odBoxOk 8
      ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_29 :
    m4lo_29_odBoxOk 8
      ⟨67, 71, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_30 :
    m4lo_29_odBoxOk 8
      ⟨71, 75, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_29_od8_31 :
    m4lo_29_odBoxOk 8
      ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_29_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_29_pPos m4lo_29_pNeg m4lo_29_pPosCol m4lo_29_pNegCol
      1016 1018 2315 2330 2000 8
      40 1 9 1 m4lo_29_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_29_od8_31 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
