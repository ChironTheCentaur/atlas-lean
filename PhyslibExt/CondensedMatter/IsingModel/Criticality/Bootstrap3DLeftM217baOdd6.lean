/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Odd Continuum Chunk 6 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..7]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_od6_0 :
    lm217ba_odBoxOk 6 ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_1 :
    lm217ba_odBoxOk 6 ⟨57, 58, 8, 33, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_2 :
    lm217ba_odBoxOk 6 ⟨116, 117, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_3 :
    lm217ba_odBoxOk 6 ⟨234, 235, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_4 :
    lm217ba_odBoxOk 6 ⟨235, 236, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_5 :
    lm217ba_odBoxOk 6 ⟨236, 237, 32, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_6 :
    lm217ba_odBoxOk 6 ⟨237, 238, 32, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_7 :
    lm217ba_odBoxOk 6 ⟨238, 239, 32, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_8 :
    lm217ba_odBoxOk 6 ⟨239, 240, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_9 :
    lm217ba_odBoxOk 6 ⟨120, 121, 16, 33, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_10 :
    lm217ba_odBoxOk 6 ⟨121, 122, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_11 :
    lm217ba_odBoxOk 6 ⟨122, 123, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_12 :
    lm217ba_odBoxOk 6 ⟨123, 125, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_13 :
    lm217ba_odBoxOk 6 ⟨125, 127, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_14 :
    lm217ba_odBoxOk 6 ⟨127, 129, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_15 :
    lm217ba_odBoxOk 6 ⟨129, 133, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_16 :
    lm217ba_odBoxOk 6 ⟨133, 137, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_17 :
    lm217ba_odBoxOk 6 ⟨137, 141, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_18 :
    lm217ba_odBoxOk 6 ⟨141, 145, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_19 :
    lm217ba_odBoxOk 6 ⟨145, 149, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_20 :
    lm217ba_odBoxOk 6 ⟨149, 157, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_21 :
    lm217ba_odBoxOk 6 ⟨157, 165, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_22 :
    lm217ba_odBoxOk 6 ⟨165, 173, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_23 :
    lm217ba_odBoxOk 6 ⟨173, 181, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_24 :
    lm217ba_odBoxOk 6 ⟨181, 189, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_25 :
    lm217ba_odBoxOk 6 ⟨189, 197, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_26 :
    lm217ba_odBoxOk 6 ⟨197, 205, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_27 :
    lm217ba_odBoxOk 6 ⟨205, 213, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_28 :
    lm217ba_odBoxOk 6 ⟨213, 229, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_29 :
    lm217ba_odBoxOk 6 ⟨229, 245, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_30 :
    lm217ba_odBoxOk 6 ⟨245, 261, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_31 :
    lm217ba_odBoxOk 6 ⟨261, 277, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_32 :
    lm217ba_odBoxOk 6 ⟨277, 293, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_33 :
    lm217ba_odBoxOk 6 ⟨293, 309, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_34 :
    lm217ba_odBoxOk 6 ⟨309, 325, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_35 :
    lm217ba_odBoxOk 6 ⟨325, 341, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_36 :
    lm217ba_odBoxOk 6 ⟨341, 357, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_37 :
    lm217ba_odBoxOk 6 ⟨357, 373, 16, 18, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_38 :
    lm217ba_odBoxOk 6 ⟨373, 405, 16, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_39 :
    lm217ba_odBoxOk 6 ⟨405, 437, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_40 :
    lm217ba_odBoxOk 6 ⟨437, 469, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_41 :
    lm217ba_odBoxOk 6 ⟨469, 501, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_42 :
    lm217ba_odBoxOk 6 ⟨501, 533, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_43 :
    lm217ba_odBoxOk 6 ⟨533, 565, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_44 :
    lm217ba_odBoxOk 6 ⟨565, 597, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od6_45 :
    lm217ba_odBoxOk 6 ⟨597, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 6
      40 1 7 1 lm217ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od6_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm217ba_od7_0 :
    lm217ba_odBoxOk 7 ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_1 :
    lm217ba_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_2 :
    lm217ba_odBoxOk 7 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_3 :
    lm217ba_odBoxOk 7 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_4 :
    lm217ba_odBoxOk 7 ⟨36, 37, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_5 :
    lm217ba_odBoxOk 7 ⟨37, 39, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_6 :
    lm217ba_odBoxOk 7 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_7 :
    lm217ba_odBoxOk 7 ⟨41, 43, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_8 :
    lm217ba_odBoxOk 7 ⟨43, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_9 :
    lm217ba_odBoxOk 7 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_10 :
    lm217ba_odBoxOk 7 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_11 :
    lm217ba_odBoxOk 7 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_12 :
    lm217ba_odBoxOk 7 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_13 :
    lm217ba_odBoxOk 7 ⟨53, 57, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_14 :
    lm217ba_odBoxOk 7 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_15 :
    lm217ba_odBoxOk 7 ⟨61, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_16 :
    lm217ba_odBoxOk 7 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_17 :
    lm217ba_odBoxOk 7 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_18 :
    lm217ba_odBoxOk 7 ⟨73, 77, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_19 :
    lm217ba_odBoxOk 7 ⟨77, 85, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_20 :
    lm217ba_odBoxOk 7 ⟨85, 93, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_21 :
    lm217ba_odBoxOk 7 ⟨93, 101, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_22 :
    lm217ba_odBoxOk 7 ⟨101, 109, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_23 :
    lm217ba_odBoxOk 7 ⟨109, 117, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_24 :
    lm217ba_odBoxOk 7 ⟨117, 125, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_25 :
    lm217ba_odBoxOk 7 ⟨125, 133, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_26 :
    lm217ba_odBoxOk 7 ⟨133, 149, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od7_27 :
    lm217ba_odBoxOk 7 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 7
      40 1 8 1 lm217ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
