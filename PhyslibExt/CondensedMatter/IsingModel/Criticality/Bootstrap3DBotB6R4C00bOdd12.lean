/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00bCore

/-!
# Mixed Odd Chunk 12 for `[0.517175,0.51735]x[1.3986,1.3988]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..15]` for `b6r4c_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_00b_od13_0 :
    b6r4c_00b_odBoxOk 13
      ⟨112, 113, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_1 :
    b6r4c_00b_odBoxOk 13
      ⟨113, 114, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_2 :
    b6r4c_00b_odBoxOk 13
      ⟨114, 115, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_3 :
    b6r4c_00b_odBoxOk 13
      ⟨115, 116, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_4 :
    b6r4c_00b_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_5 :
    b6r4c_00b_odBoxOk 13
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_6 :
    b6r4c_00b_odBoxOk 13
      ⟨118, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_7 :
    b6r4c_00b_odBoxOk 13
      ⟨119, 120, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_8 :
    b6r4c_00b_odBoxOk 13
      ⟨120, 121, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_9 :
    b6r4c_00b_odBoxOk 13
      ⟨121, 122, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_10 :
    b6r4c_00b_odBoxOk 13
      ⟨61, 62, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_11 :
    b6r4c_00b_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_12 :
    b6r4c_00b_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_13 :
    b6r4c_00b_odBoxOk 13
      ⟨64, 65, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_14 :
    b6r4c_00b_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_15 :
    b6r4c_00b_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_16 :
    b6r4c_00b_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_17 :
    b6r4c_00b_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_18 :
    b6r4c_00b_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_19 :
    b6r4c_00b_odBoxOk 13
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_20 :
    b6r4c_00b_odBoxOk 13
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_21 :
    b6r4c_00b_odBoxOk 13
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_22 :
    b6r4c_00b_odBoxOk 13
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_23 :
    b6r4c_00b_odBoxOk 13
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_24 :
    b6r4c_00b_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_25 :
    b6r4c_00b_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_26 :
    b6r4c_00b_odBoxOk 13
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_27 :
    b6r4c_00b_odBoxOk 13
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_28 :
    b6r4c_00b_odBoxOk 13
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_29 :
    b6r4c_00b_odBoxOk 13
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_30 :
    b6r4c_00b_odBoxOk 13
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_31 :
    b6r4c_00b_odBoxOk 13
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_32 :
    b6r4c_00b_odBoxOk 13
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_33 :
    b6r4c_00b_odBoxOk 13
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_34 :
    b6r4c_00b_odBoxOk 13
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_35 :
    b6r4c_00b_odBoxOk 13
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_36 :
    b6r4c_00b_odBoxOk 13
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_37 :
    b6r4c_00b_odBoxOk 13
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_38 :
    b6r4c_00b_odBoxOk 13
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_39 :
    b6r4c_00b_odBoxOk 13
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_40 :
    b6r4c_00b_odBoxOk 13
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_41 :
    b6r4c_00b_odBoxOk 13
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_42 :
    b6r4c_00b_odBoxOk 13
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_43 :
    b6r4c_00b_odBoxOk 13
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_44 :
    b6r4c_00b_odBoxOk 13
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_45 :
    b6r4c_00b_odBoxOk 13
      ⟨30, 31, 1, 18, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_46 :
    b6r4c_00b_odBoxOk 13
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_47 :
    b6r4c_00b_odBoxOk 13
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_48 :
    b6r4c_00b_odBoxOk 13
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_49 :
    b6r4c_00b_odBoxOk 13
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_50 :
    b6r4c_00b_odBoxOk 13
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_51 :
    b6r4c_00b_odBoxOk 13
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_52 :
    b6r4c_00b_odBoxOk 13
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_53 :
    b6r4c_00b_odBoxOk 13
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_54 :
    b6r4c_00b_odBoxOk 13
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_55 :
    b6r4c_00b_odBoxOk 13
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_56 :
    b6r4c_00b_odBoxOk 13
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_57 :
    b6r4c_00b_odBoxOk 13
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_58 :
    b6r4c_00b_odBoxOk 13
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_59 :
    b6r4c_00b_odBoxOk 13
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_60 :
    b6r4c_00b_odBoxOk 13
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_61 :
    b6r4c_00b_odBoxOk 13
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od13_62 :
    b6r4c_00b_odBoxOk 13
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r4c_00b_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 13
      48 1 14 1 b6r4c_00b_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od13_62 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_00b_od14_0 :
    b6r4c_00b_odBoxOk 14
      ⟨60, 61, 4, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_1 :
    b6r4c_00b_odBoxOk 14
      ⟨61, 62, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_2 :
    b6r4c_00b_odBoxOk 14
      ⟨62, 63, 4, 33, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_3 :
    b6r4c_00b_odBoxOk 14
      ⟨63, 64, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_4 :
    b6r4c_00b_odBoxOk 14
      ⟨64, 65, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_5 :
    b6r4c_00b_odBoxOk 14
      ⟨65, 66, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_6 :
    b6r4c_00b_odBoxOk 14
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_7 :
    b6r4c_00b_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_8 :
    b6r4c_00b_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_9 :
    b6r4c_00b_odBoxOk 14
      ⟨69, 70, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_10 :
    b6r4c_00b_odBoxOk 14
      ⟨70, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_11 :
    b6r4c_00b_odBoxOk 14
      ⟨71, 72, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_12 :
    b6r4c_00b_odBoxOk 14
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_13 :
    b6r4c_00b_odBoxOk 14
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_14 :
    b6r4c_00b_odBoxOk 14
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_15 :
    b6r4c_00b_odBoxOk 14
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_16 :
    b6r4c_00b_odBoxOk 14
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_17 :
    b6r4c_00b_odBoxOk 14
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_18 :
    b6r4c_00b_odBoxOk 14
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_19 :
    b6r4c_00b_odBoxOk 14
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_20 :
    b6r4c_00b_odBoxOk 14
      ⟨80, 81, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_21 :
    b6r4c_00b_odBoxOk 14
      ⟨81, 83, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_22 :
    b6r4c_00b_odBoxOk 14
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_23 :
    b6r4c_00b_odBoxOk 14
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_24 :
    b6r4c_00b_odBoxOk 14
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_25 :
    b6r4c_00b_odBoxOk 14
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_26 :
    b6r4c_00b_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_27 :
    b6r4c_00b_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_28 :
    b6r4c_00b_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_29 :
    b6r4c_00b_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_30 :
    b6r4c_00b_odBoxOk 14
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_31 :
    b6r4c_00b_odBoxOk 14
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_32 :
    b6r4c_00b_odBoxOk 14
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_33 :
    b6r4c_00b_odBoxOk 14
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_34 :
    b6r4c_00b_odBoxOk 14
      ⟨107, 111, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_35 :
    b6r4c_00b_odBoxOk 14
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_36 :
    b6r4c_00b_odBoxOk 14
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_37 :
    b6r4c_00b_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_38 :
    b6r4c_00b_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_39 :
    b6r4c_00b_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_40 :
    b6r4c_00b_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_41 :
    b6r4c_00b_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_42 :
    b6r4c_00b_odBoxOk 14
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_43 :
    b6r4c_00b_odBoxOk 14
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_44 :
    b6r4c_00b_odBoxOk 14
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_45 :
    b6r4c_00b_odBoxOk 14
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_46 :
    b6r4c_00b_odBoxOk 14
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_47 :
    b6r4c_00b_odBoxOk 14
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_48 :
    b6r4c_00b_odBoxOk 14
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_49 :
    b6r4c_00b_odBoxOk 14
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_50 :
    b6r4c_00b_odBoxOk 14
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_51 :
    b6r4c_00b_odBoxOk 14
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od14_52 :
    b6r4c_00b_odBoxOk 14
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4c_00b_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 14
      48 1 15 1 b6r4c_00b_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od14_52 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r4c_00b_od15_0 :
    b6r4c_00b_odBoxOk 15
      ⟨128, 129, 8, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_1 :
    b6r4c_00b_odBoxOk 15
      ⟨129, 130, 8, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_2 :
    b6r4c_00b_odBoxOk 15
      ⟨130, 131, 8, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_3 :
    b6r4c_00b_odBoxOk 15
      ⟨131, 132, 8, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_4 :
    b6r4c_00b_odBoxOk 15
      ⟨132, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_5 :
    b6r4c_00b_odBoxOk 15
      ⟨133, 135, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_6 :
    b6r4c_00b_odBoxOk 15
      ⟨135, 137, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_7 :
    b6r4c_00b_odBoxOk 15
      ⟨137, 139, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_8 :
    b6r4c_00b_odBoxOk 15
      ⟨139, 141, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_9 :
    b6r4c_00b_odBoxOk 15
      ⟨141, 143, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_10 :
    b6r4c_00b_odBoxOk 15
      ⟨143, 145, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_11 :
    b6r4c_00b_odBoxOk 15
      ⟨145, 147, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_12 :
    b6r4c_00b_odBoxOk 15
      ⟨147, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_13 :
    b6r4c_00b_odBoxOk 15
      ⟨149, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_14 :
    b6r4c_00b_odBoxOk 15
      ⟨151, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_15 :
    b6r4c_00b_odBoxOk 15
      ⟨153, 155, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_16 :
    b6r4c_00b_odBoxOk 15
      ⟨155, 159, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_17 :
    b6r4c_00b_odBoxOk 15
      ⟨159, 163, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_18 :
    b6r4c_00b_odBoxOk 15
      ⟨163, 167, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_19 :
    b6r4c_00b_odBoxOk 15
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_20 :
    b6r4c_00b_odBoxOk 15
      ⟨171, 175, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_21 :
    b6r4c_00b_odBoxOk 15
      ⟨175, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_22 :
    b6r4c_00b_odBoxOk 15
      ⟨179, 183, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_23 :
    b6r4c_00b_odBoxOk 15
      ⟨183, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_24 :
    b6r4c_00b_odBoxOk 15
      ⟨187, 191, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_25 :
    b6r4c_00b_odBoxOk 15
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_26 :
    b6r4c_00b_odBoxOk 15
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_27 :
    b6r4c_00b_odBoxOk 15
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_28 :
    b6r4c_00b_odBoxOk 15
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_29 :
    b6r4c_00b_odBoxOk 15
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_30 :
    b6r4c_00b_odBoxOk 15
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_31 :
    b6r4c_00b_odBoxOk 15
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_32 :
    b6r4c_00b_odBoxOk 15
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_33 :
    b6r4c_00b_odBoxOk 15
      ⟨223, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_34 :
    b6r4c_00b_odBoxOk 15
      ⟨227, 231, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_35 :
    b6r4c_00b_odBoxOk 15
      ⟨231, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_36 :
    b6r4c_00b_odBoxOk 15
      ⟨235, 239, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_37 :
    b6r4c_00b_odBoxOk 15
      ⟨239, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_38 :
    b6r4c_00b_odBoxOk 15
      ⟨243, 247, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_39 :
    b6r4c_00b_odBoxOk 15
      ⟨247, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_40 :
    b6r4c_00b_odBoxOk 15
      ⟨251, 259, 8, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_41 :
    b6r4c_00b_odBoxOk 15
      ⟨259, 267, 8, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_42 :
    b6r4c_00b_odBoxOk 15
      ⟨267, 275, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_43 :
    b6r4c_00b_odBoxOk 15
      ⟨275, 283, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_44 :
    b6r4c_00b_odBoxOk 15
      ⟨283, 291, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_45 :
    b6r4c_00b_odBoxOk 15
      ⟨291, 299, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_46 :
    b6r4c_00b_odBoxOk 15
      ⟨299, 307, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_47 :
    b6r4c_00b_odBoxOk 15
      ⟨307, 315, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_48 :
    b6r4c_00b_odBoxOk 15
      ⟨315, 323, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_49 :
    b6r4c_00b_odBoxOk 15
      ⟨323, 331, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_50 :
    b6r4c_00b_odBoxOk 15
      ⟨331, 339, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_51 :
    b6r4c_00b_odBoxOk 15
      ⟨339, 347, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_52 :
    b6r4c_00b_odBoxOk 15
      ⟨347, 355, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_53 :
    b6r4c_00b_odBoxOk 15
      ⟨355, 363, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_54 :
    b6r4c_00b_odBoxOk 15
      ⟨363, 371, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od15_55 :
    b6r4c_00b_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r4c_00b_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 15
      48 1 16 1 b6r4c_00b_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od15_55 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
