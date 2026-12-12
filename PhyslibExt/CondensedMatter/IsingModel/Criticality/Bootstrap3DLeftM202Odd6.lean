/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM202Core

/-!
# Mixed Odd Continuum Chunk 6 for `[0.5030, 0.5045] x [1.1150, 1.1275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..7]` for `lm202` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm202_od6_0 :
    lm202_odBoxOk 6 ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od6_1 :
    lm202_odBoxOk 6 ⟨57, 58, 8, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od6_2 :
    lm202_odBoxOk 6 ⟨116, 117, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od6_3 :
    lm202_odBoxOk 6 ⟨117, 118, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od6_4 :
    lm202_odBoxOk 6 ⟨118, 119, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od6_5 :
    lm202_odBoxOk 6 ⟨119, 120, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od6_6 :
    lm202_odBoxOk 6 ⟨120, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_7 :
    lm202_odBoxOk 6 ⟨121, 123, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_8 :
    lm202_odBoxOk 6 ⟨123, 125, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_9 :
    lm202_odBoxOk 6 ⟨125, 127, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_10 :
    lm202_odBoxOk 6 ⟨127, 131, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_11 :
    lm202_odBoxOk 6 ⟨131, 135, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_12 :
    lm202_odBoxOk 6 ⟨135, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_13 :
    lm202_odBoxOk 6 ⟨139, 143, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_14 :
    lm202_odBoxOk 6 ⟨143, 147, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_15 :
    lm202_odBoxOk 6 ⟨147, 155, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_16 :
    lm202_odBoxOk 6 ⟨155, 163, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_17 :
    lm202_odBoxOk 6 ⟨163, 171, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_18 :
    lm202_odBoxOk 6 ⟨171, 179, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_19 :
    lm202_odBoxOk 6 ⟨179, 187, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_20 :
    lm202_odBoxOk 6 ⟨187, 195, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_21 :
    lm202_odBoxOk 6 ⟨195, 203, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_22 :
    lm202_odBoxOk 6 ⟨203, 211, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_23 :
    lm202_odBoxOk 6 ⟨211, 227, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_24 :
    lm202_odBoxOk 6 ⟨227, 243, 16, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_25 :
    lm202_odBoxOk 6 ⟨243, 259, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_26 :
    lm202_odBoxOk 6 ⟨259, 275, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_27 :
    lm202_odBoxOk 6 ⟨275, 291, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_28 :
    lm202_odBoxOk 6 ⟨291, 307, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_29 :
    lm202_odBoxOk 6 ⟨307, 323, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_30 :
    lm202_odBoxOk 6 ⟨323, 339, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_31 :
    lm202_odBoxOk 6 ⟨339, 355, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_32 :
    lm202_odBoxOk 6 ⟨355, 371, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_33 :
    lm202_odBoxOk 6 ⟨371, 403, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_34 :
    lm202_odBoxOk 6 ⟨403, 435, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_35 :
    lm202_odBoxOk 6 ⟨435, 467, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_36 :
    lm202_odBoxOk 6 ⟨467, 499, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_37 :
    lm202_odBoxOk 6 ⟨499, 531, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_38 :
    lm202_odBoxOk 6 ⟨531, 563, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_39 :
    lm202_odBoxOk 6 ⟨563, 595, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od6_40 :
    lm202_odBoxOk 6 ⟨595, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 6
      40 1 7 1 lm202_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od6_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm202_od7_0 :
    lm202_odBoxOk 7 ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od7_1 :
    lm202_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm202_od7_2 :
    lm202_odBoxOk 7 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_3 :
    lm202_odBoxOk 7 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_4 :
    lm202_odBoxOk 7 ⟨36, 37, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_5 :
    lm202_odBoxOk 7 ⟨37, 39, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_6 :
    lm202_odBoxOk 7 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_7 :
    lm202_odBoxOk 7 ⟨41, 43, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_8 :
    lm202_odBoxOk 7 ⟨43, 45, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_9 :
    lm202_odBoxOk 7 ⟨45, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_10 :
    lm202_odBoxOk 7 ⟨47, 49, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_11 :
    lm202_odBoxOk 7 ⟨49, 51, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_12 :
    lm202_odBoxOk 7 ⟨51, 53, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_13 :
    lm202_odBoxOk 7 ⟨53, 57, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_14 :
    lm202_odBoxOk 7 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_15 :
    lm202_odBoxOk 7 ⟨61, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_16 :
    lm202_odBoxOk 7 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_17 :
    lm202_odBoxOk 7 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_18 :
    lm202_odBoxOk 7 ⟨73, 77, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_19 :
    lm202_odBoxOk 7 ⟨77, 85, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_20 :
    lm202_odBoxOk 7 ⟨85, 93, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_21 :
    lm202_odBoxOk 7 ⟨93, 101, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_22 :
    lm202_odBoxOk 7 ⟨101, 109, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_23 :
    lm202_odBoxOk 7 ⟨109, 117, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_24 :
    lm202_odBoxOk 7 ⟨117, 125, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_25 :
    lm202_odBoxOk 7 ⟨125, 133, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_26 :
    lm202_odBoxOk 7 ⟨133, 149, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm202_od7_27 :
    lm202_odBoxOk 7 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm202_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm202_pPos lm202_pNeg
      lm202_pPosCol lm202_pNegCol 1006 1009 2230 2255 2000 7
      40 1 8 1 lm202_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm202_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
