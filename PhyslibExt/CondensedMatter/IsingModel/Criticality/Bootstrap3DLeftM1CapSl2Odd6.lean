/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl2Core

/-!
# Mixed Odd Continuum Chunk 6 for `[0.501828125, 0.501875] x [1.1205, 1.1355]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..8]` for `lm1CapSl2` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl2_od6_0 :
    lm1CapSl2_odBoxOk 6 ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_1 :
    lm1CapSl2_odBoxOk 6 ⟨57, 58, 8, 33, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_2 :
    lm1CapSl2_odBoxOk 6 ⟨116, 117, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_3 :
    lm1CapSl2_odBoxOk 6 ⟨117, 118, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_4 :
    lm1CapSl2_odBoxOk 6 ⟨118, 119, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_5 :
    lm1CapSl2_odBoxOk 6 ⟨119, 120, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_6 :
    lm1CapSl2_odBoxOk 6 ⟨120, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_7 :
    lm1CapSl2_odBoxOk 6 ⟨121, 123, 16, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_8 :
    lm1CapSl2_odBoxOk 6 ⟨123, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_9 :
    lm1CapSl2_odBoxOk 6 ⟨125, 127, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_10 :
    lm1CapSl2_odBoxOk 6 ⟨127, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_11 :
    lm1CapSl2_odBoxOk 6 ⟨131, 135, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_12 :
    lm1CapSl2_odBoxOk 6 ⟨135, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_13 :
    lm1CapSl2_odBoxOk 6 ⟨139, 143, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_14 :
    lm1CapSl2_odBoxOk 6 ⟨143, 147, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_15 :
    lm1CapSl2_odBoxOk 6 ⟨147, 155, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_16 :
    lm1CapSl2_odBoxOk 6 ⟨155, 163, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_17 :
    lm1CapSl2_odBoxOk 6 ⟨163, 171, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_18 :
    lm1CapSl2_odBoxOk 6 ⟨171, 179, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_19 :
    lm1CapSl2_odBoxOk 6 ⟨179, 187, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_20 :
    lm1CapSl2_odBoxOk 6 ⟨187, 195, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_21 :
    lm1CapSl2_odBoxOk 6 ⟨195, 211, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_22 :
    lm1CapSl2_odBoxOk 6 ⟨211, 227, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_23 :
    lm1CapSl2_odBoxOk 6 ⟨227, 243, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_24 :
    lm1CapSl2_odBoxOk 6 ⟨243, 259, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_25 :
    lm1CapSl2_odBoxOk 6 ⟨259, 275, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_26 :
    lm1CapSl2_odBoxOk 6 ⟨275, 291, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_27 :
    lm1CapSl2_odBoxOk 6 ⟨291, 307, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_28 :
    lm1CapSl2_odBoxOk 6 ⟨307, 323, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_29 :
    lm1CapSl2_odBoxOk 6 ⟨323, 339, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_30 :
    lm1CapSl2_odBoxOk 6 ⟨339, 371, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_31 :
    lm1CapSl2_odBoxOk 6 ⟨371, 403, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_32 :
    lm1CapSl2_odBoxOk 6 ⟨403, 435, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_33 :
    lm1CapSl2_odBoxOk 6 ⟨435, 467, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_34 :
    lm1CapSl2_odBoxOk 6 ⟨467, 499, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_35 :
    lm1CapSl2_odBoxOk 6 ⟨499, 531, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_36 :
    lm1CapSl2_odBoxOk 6 ⟨531, 563, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_37 :
    lm1CapSl2_odBoxOk 6 ⟨563, 595, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od6_38 :
    lm1CapSl2_odBoxOk 6 ⟨595, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl2_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_pPos lm1CapSl2_pNeg
      lm1CapSl2_pPosCol lm1CapSl2_pNegCol 32117 32120 71712 72672 64000 6
      40 1 7 1 lm1CapSl2_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od6_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1CapSl2_od7_0 :
    lm1CapSl2_odBoxOk 7 ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_1 :
    lm1CapSl2_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_2 :
    lm1CapSl2_odBoxOk 7 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_3 :
    lm1CapSl2_odBoxOk 7 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_4 :
    lm1CapSl2_odBoxOk 7 ⟨36, 37, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_5 :
    lm1CapSl2_odBoxOk 7 ⟨37, 39, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_6 :
    lm1CapSl2_odBoxOk 7 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_7 :
    lm1CapSl2_odBoxOk 7 ⟨41, 43, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_8 :
    lm1CapSl2_odBoxOk 7 ⟨43, 45, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_9 :
    lm1CapSl2_odBoxOk 7 ⟨45, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_10 :
    lm1CapSl2_odBoxOk 7 ⟨47, 49, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_11 :
    lm1CapSl2_odBoxOk 7 ⟨49, 51, 4, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_12 :
    lm1CapSl2_odBoxOk 7 ⟨51, 55, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_13 :
    lm1CapSl2_odBoxOk 7 ⟨55, 59, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_14 :
    lm1CapSl2_odBoxOk 7 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_15 :
    lm1CapSl2_odBoxOk 7 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_16 :
    lm1CapSl2_odBoxOk 7 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_17 :
    lm1CapSl2_odBoxOk 7 ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_18 :
    lm1CapSl2_odBoxOk 7 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_19 :
    lm1CapSl2_odBoxOk 7 ⟨79, 87, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_20 :
    lm1CapSl2_odBoxOk 7 ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_21 :
    lm1CapSl2_odBoxOk 7 ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_22 :
    lm1CapSl2_odBoxOk 7 ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_23 :
    lm1CapSl2_odBoxOk 7 ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_24 :
    lm1CapSl2_odBoxOk 7 ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_25 :
    lm1CapSl2_odBoxOk 7 ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_26 :
    lm1CapSl2_odBoxOk 7 ⟨135, 151, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od7_27 :
    lm1CapSl2_odBoxOk 7 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl2_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_pPos lm1CapSl2_pNeg
      lm1CapSl2_pPosCol lm1CapSl2_pNegCol 32117 32120 71712 72672 64000 7
      40 1 8 1 lm1CapSl2_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1CapSl2_od8_0 :
    lm1CapSl2_odBoxOk 8 ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_1 :
    lm1CapSl2_odBoxOk 8 ⟨37, 38, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_2 :
    lm1CapSl2_odBoxOk 8 ⟨38, 39, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_3 :
    lm1CapSl2_odBoxOk 8 ⟨39, 40, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_4 :
    lm1CapSl2_odBoxOk 8 ⟨40, 41, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_5 :
    lm1CapSl2_odBoxOk 8 ⟨41, 42, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_6 :
    lm1CapSl2_odBoxOk 8 ⟨21, 22, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_7 :
    lm1CapSl2_odBoxOk 8 ⟨22, 23, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_8 :
    lm1CapSl2_odBoxOk 8 ⟨23, 24, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_9 :
    lm1CapSl2_odBoxOk 8 ⟨24, 25, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_10 :
    lm1CapSl2_odBoxOk 8 ⟨25, 26, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_11 :
    lm1CapSl2_odBoxOk 8 ⟨26, 27, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_12 :
    lm1CapSl2_odBoxOk 8 ⟨27, 29, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_13 :
    lm1CapSl2_odBoxOk 8 ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_14 :
    lm1CapSl2_odBoxOk 8 ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_15 :
    lm1CapSl2_odBoxOk 8 ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_16 :
    lm1CapSl2_odBoxOk 8 ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_17 :
    lm1CapSl2_odBoxOk 8 ⟨37, 39, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_18 :
    lm1CapSl2_odBoxOk 8 ⟨39, 41, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_19 :
    lm1CapSl2_odBoxOk 8 ⟨41, 43, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_20 :
    lm1CapSl2_odBoxOk 8 ⟨43, 47, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_21 :
    lm1CapSl2_odBoxOk 8 ⟨47, 51, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_22 :
    lm1CapSl2_odBoxOk 8 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_23 :
    lm1CapSl2_odBoxOk 8 ⟨55, 59, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_24 :
    lm1CapSl2_odBoxOk 8 ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_25 :
    lm1CapSl2_odBoxOk 8 ⟨63, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_26 :
    lm1CapSl2_odBoxOk 8 ⟨67, 71, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_27 :
    lm1CapSl2_odBoxOk 8 ⟨71, 75, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl2_od8_28 :
    lm1CapSl2_odBoxOk 8 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl2_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl2_pPos lm1CapSl2_pNeg
      lm1CapSl2_pPosCol lm1CapSl2_pNegCol 32117 32120 71712 72672 64000 8
      40 1 9 1 lm1CapSl2_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl2_od8_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
