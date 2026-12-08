/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCore

/-!
# Mixed Odd Continuum Chunk 6 for `[0.5030, 0.5045] x [1.186875, 1.1900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..8]` for `lm207bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207bb_od6_0 :
    lm207bb_odBoxOk 6 ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_1 :
    lm207bb_odBoxOk 6 ⟨57, 58, 8, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_2 :
    lm207bb_odBoxOk 6 ⟨116, 117, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_3 :
    lm207bb_odBoxOk 6 ⟨117, 118, 16, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_4 :
    lm207bb_odBoxOk 6 ⟨236, 237, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_5 :
    lm207bb_odBoxOk 6 ⟨237, 238, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_6 :
    lm207bb_odBoxOk 6 ⟨238, 239, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_7 :
    lm207bb_odBoxOk 6 ⟨239, 241, 32, 33, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_8 :
    lm207bb_odBoxOk 6 ⟨241, 243, 32, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_9 :
    lm207bb_odBoxOk 6 ⟨243, 245, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_10 :
    lm207bb_odBoxOk 6 ⟨245, 249, 32, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_11 :
    lm207bb_odBoxOk 6 ⟨249, 253, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_12 :
    lm207bb_odBoxOk 6 ⟨253, 257, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_13 :
    lm207bb_odBoxOk 6 ⟨257, 265, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_14 :
    lm207bb_odBoxOk 6 ⟨265, 273, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_15 :
    lm207bb_odBoxOk 6 ⟨273, 281, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_16 :
    lm207bb_odBoxOk 6 ⟨281, 289, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_17 :
    lm207bb_odBoxOk 6 ⟨289, 297, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_18 :
    lm207bb_odBoxOk 6 ⟨297, 313, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_19 :
    lm207bb_odBoxOk 6 ⟨313, 329, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_20 :
    lm207bb_odBoxOk 6 ⟨329, 345, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_21 :
    lm207bb_odBoxOk 6 ⟨345, 361, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_22 :
    lm207bb_odBoxOk 6 ⟨361, 377, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_23 :
    lm207bb_odBoxOk 6 ⟨377, 393, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_24 :
    lm207bb_odBoxOk 6 ⟨393, 409, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_25 :
    lm207bb_odBoxOk 6 ⟨409, 425, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_26 :
    lm207bb_odBoxOk 6 ⟨425, 457, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_27 :
    lm207bb_odBoxOk 6 ⟨457, 489, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_28 :
    lm207bb_odBoxOk 6 ⟨489, 521, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_29 :
    lm207bb_odBoxOk 6 ⟨521, 553, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_30 :
    lm207bb_odBoxOk 6 ⟨553, 585, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_31 :
    lm207bb_odBoxOk 6 ⟨585, 617, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_32 :
    lm207bb_odBoxOk 6 ⟨617, 649, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_33 :
    lm207bb_odBoxOk 6 ⟨649, 681, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_34 :
    lm207bb_odBoxOk 6 ⟨681, 713, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_35 :
    lm207bb_odBoxOk 6 ⟨713, 745, 32, 18, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_36 :
    lm207bb_odBoxOk 6 ⟨745, 809, 32, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_37 :
    lm207bb_odBoxOk 6 ⟨809, 873, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_38 :
    lm207bb_odBoxOk 6 ⟨873, 937, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_39 :
    lm207bb_odBoxOk 6 ⟨937, 1001, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_40 :
    lm207bb_odBoxOk 6 ⟨1001, 1065, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_41 :
    lm207bb_odBoxOk 6 ⟨1065, 1129, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_42 :
    lm207bb_odBoxOk 6 ⟨1129, 1193, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od6_43 :
    lm207bb_odBoxOk 6 ⟨1193, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 6
      40 1 7 1 lm207bb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od6_43 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od7_0 :
    lm207bb_odBoxOk 7 ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_1 :
    lm207bb_odBoxOk 7 ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_2 :
    lm207bb_odBoxOk 7 ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_3 :
    lm207bb_odBoxOk 7 ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_4 :
    lm207bb_odBoxOk 7 ⟨36, 37, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_5 :
    lm207bb_odBoxOk 7 ⟨37, 39, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_6 :
    lm207bb_odBoxOk 7 ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_7 :
    lm207bb_odBoxOk 7 ⟨41, 43, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_8 :
    lm207bb_odBoxOk 7 ⟨43, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_9 :
    lm207bb_odBoxOk 7 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_10 :
    lm207bb_odBoxOk 7 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_11 :
    lm207bb_odBoxOk 7 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_12 :
    lm207bb_odBoxOk 7 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_13 :
    lm207bb_odBoxOk 7 ⟨53, 57, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_14 :
    lm207bb_odBoxOk 7 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_15 :
    lm207bb_odBoxOk 7 ⟨61, 65, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_16 :
    lm207bb_odBoxOk 7 ⟨65, 69, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_17 :
    lm207bb_odBoxOk 7 ⟨69, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_18 :
    lm207bb_odBoxOk 7 ⟨73, 77, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_19 :
    lm207bb_odBoxOk 7 ⟨77, 85, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_20 :
    lm207bb_odBoxOk 7 ⟨85, 93, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_21 :
    lm207bb_odBoxOk 7 ⟨93, 101, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_22 :
    lm207bb_odBoxOk 7 ⟨101, 109, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_23 :
    lm207bb_odBoxOk 7 ⟨109, 117, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_24 :
    lm207bb_odBoxOk 7 ⟨117, 125, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_25 :
    lm207bb_odBoxOk 7 ⟨125, 133, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_26 :
    lm207bb_odBoxOk 7 ⟨133, 149, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od7_27 :
    lm207bb_odBoxOk 7 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 7
      40 1 8 1 lm207bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od7_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm207bb_od8_0 :
    lm207bb_odBoxOk 8 ⟨36, 37, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_1 :
    lm207bb_odBoxOk 8 ⟨37, 38, 4, 31, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_2 :
    lm207bb_odBoxOk 8 ⟨76, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_3 :
    lm207bb_odBoxOk 8 ⟨77, 78, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_4 :
    lm207bb_odBoxOk 8 ⟨39, 40, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_5 :
    lm207bb_odBoxOk 8 ⟨40, 41, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_6 :
    lm207bb_odBoxOk 8 ⟨41, 42, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_7 :
    lm207bb_odBoxOk 8 ⟨42, 43, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_8 :
    lm207bb_odBoxOk 8 ⟨43, 45, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_9 :
    lm207bb_odBoxOk 8 ⟨45, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_10 :
    lm207bb_odBoxOk 8 ⟨47, 49, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_11 :
    lm207bb_odBoxOk 8 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_12 :
    lm207bb_odBoxOk 8 ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_13 :
    lm207bb_odBoxOk 8 ⟨53, 55, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_14 :
    lm207bb_odBoxOk 8 ⟨55, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_15 :
    lm207bb_odBoxOk 8 ⟨57, 59, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_16 :
    lm207bb_odBoxOk 8 ⟨59, 63, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_17 :
    lm207bb_odBoxOk 8 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_18 :
    lm207bb_odBoxOk 8 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_19 :
    lm207bb_odBoxOk 8 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_20 :
    lm207bb_odBoxOk 8 ⟨75, 79, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_21 :
    lm207bb_odBoxOk 8 ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_22 :
    lm207bb_odBoxOk 8 ⟨83, 87, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_23 :
    lm207bb_odBoxOk 8 ⟨87, 91, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_24 :
    lm207bb_odBoxOk 8 ⟨91, 95, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_25 :
    lm207bb_odBoxOk 8 ⟨95, 103, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_26 :
    lm207bb_odBoxOk 8 ⟨103, 111, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_27 :
    lm207bb_odBoxOk 8 ⟨111, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_28 :
    lm207bb_odBoxOk 8 ⟨119, 127, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_29 :
    lm207bb_odBoxOk 8 ⟨127, 135, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_30 :
    lm207bb_odBoxOk 8 ⟨135, 143, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_31 :
    lm207bb_odBoxOk 8 ⟨143, 151, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207bb_od8_32 :
    lm207bb_odBoxOk 8 ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm207bb_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_pPos lm207bb_pNeg
      lm207bb_pPosCol lm207bb_pNegCol 4024 4036 9495 9520 8000 8
      40 1 9 1 lm207bb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207bb_od8_32 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
