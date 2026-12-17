/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 12 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..15]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od13_0 :
    b4_10bbbbb_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_1 :
    b4_10bbbbb_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_2 :
    b4_10bbbbb_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_3 :
    b4_10bbbbb_odBoxOk 13
      ⟨59, 60, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_4 :
    b4_10bbbbb_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_5 :
    b4_10bbbbb_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_6 :
    b4_10bbbbb_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_7 :
    b4_10bbbbb_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_8 :
    b4_10bbbbb_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_9 :
    b4_10bbbbb_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_10 :
    b4_10bbbbb_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_11 :
    b4_10bbbbb_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_12 :
    b4_10bbbbb_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_13 :
    b4_10bbbbb_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_14 :
    b4_10bbbbb_odBoxOk 13
      ⟨35, 36, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_15 :
    b4_10bbbbb_odBoxOk 13
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_16 :
    b4_10bbbbb_odBoxOk 13
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_17 :
    b4_10bbbbb_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_18 :
    b4_10bbbbb_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_19 :
    b4_10bbbbb_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_20 :
    b4_10bbbbb_odBoxOk 13
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_21 :
    b4_10bbbbb_odBoxOk 13
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_22 :
    b4_10bbbbb_odBoxOk 13
      ⟨43, 45, 2, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_23 :
    b4_10bbbbb_odBoxOk 13
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_24 :
    b4_10bbbbb_odBoxOk 13
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_25 :
    b4_10bbbbb_odBoxOk 13
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_26 :
    b4_10bbbbb_odBoxOk 13
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_27 :
    b4_10bbbbb_odBoxOk 13
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_28 :
    b4_10bbbbb_odBoxOk 13
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_29 :
    b4_10bbbbb_odBoxOk 13
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_30 :
    b4_10bbbbb_odBoxOk 13
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_31 :
    b4_10bbbbb_odBoxOk 13
      ⟨61, 65, 2, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_32 :
    b4_10bbbbb_odBoxOk 13
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_33 :
    b4_10bbbbb_odBoxOk 13
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_34 :
    b4_10bbbbb_odBoxOk 13
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_35 :
    b4_10bbbbb_odBoxOk 13
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_36 :
    b4_10bbbbb_odBoxOk 13
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_37 :
    b4_10bbbbb_odBoxOk 13
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_38 :
    b4_10bbbbb_odBoxOk 13
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od13_39 :
    b4_10bbbbb_odBoxOk 13
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 13
      48 1 14 1 b4_10bbbbb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od13_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbbbb_od14_0 :
    b4_10bbbbb_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_1 :
    b4_10bbbbb_odBoxOk 14
      ⟨121, 122, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_2 :
    b4_10bbbbb_odBoxOk 14
      ⟨122, 123, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_3 :
    b4_10bbbbb_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_4 :
    b4_10bbbbb_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_5 :
    b4_10bbbbb_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_6 :
    b4_10bbbbb_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_7 :
    b4_10bbbbb_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_8 :
    b4_10bbbbb_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_9 :
    b4_10bbbbb_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_10 :
    b4_10bbbbb_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_11 :
    b4_10bbbbb_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_12 :
    b4_10bbbbb_odBoxOk 14
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_13 :
    b4_10bbbbb_odBoxOk 14
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_14 :
    b4_10bbbbb_odBoxOk 14
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_15 :
    b4_10bbbbb_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_16 :
    b4_10bbbbb_odBoxOk 14
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_17 :
    b4_10bbbbb_odBoxOk 14
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_18 :
    b4_10bbbbb_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_19 :
    b4_10bbbbb_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_20 :
    b4_10bbbbb_odBoxOk 14
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_21 :
    b4_10bbbbb_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_22 :
    b4_10bbbbb_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_23 :
    b4_10bbbbb_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_24 :
    b4_10bbbbb_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_25 :
    b4_10bbbbb_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_26 :
    b4_10bbbbb_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_27 :
    b4_10bbbbb_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_28 :
    b4_10bbbbb_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_29 :
    b4_10bbbbb_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_30 :
    b4_10bbbbb_odBoxOk 14
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_31 :
    b4_10bbbbb_odBoxOk 14
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_32 :
    b4_10bbbbb_odBoxOk 14
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_33 :
    b4_10bbbbb_odBoxOk 14
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_34 :
    b4_10bbbbb_odBoxOk 14
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_35 :
    b4_10bbbbb_odBoxOk 14
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_36 :
    b4_10bbbbb_odBoxOk 14
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_37 :
    b4_10bbbbb_odBoxOk 14
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_38 :
    b4_10bbbbb_odBoxOk 14
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_39 :
    b4_10bbbbb_odBoxOk 14
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_40 :
    b4_10bbbbb_odBoxOk 14
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_41 :
    b4_10bbbbb_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_42 :
    b4_10bbbbb_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_43 :
    b4_10bbbbb_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_44 :
    b4_10bbbbb_odBoxOk 14
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_45 :
    b4_10bbbbb_odBoxOk 14
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_46 :
    b4_10bbbbb_odBoxOk 14
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_47 :
    b4_10bbbbb_odBoxOk 14
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_48 :
    b4_10bbbbb_odBoxOk 14
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_49 :
    b4_10bbbbb_odBoxOk 14
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_50 :
    b4_10bbbbb_odBoxOk 14
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_51 :
    b4_10bbbbb_odBoxOk 14
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_52 :
    b4_10bbbbb_odBoxOk 14
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_53 :
    b4_10bbbbb_odBoxOk 14
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od14_54 :
    b4_10bbbbb_odBoxOk 14
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 14
      48 1 15 1 b4_10bbbbb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od14_54 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbbbb_od15_0 :
    b4_10bbbbb_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_1 :
    b4_10bbbbb_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_2 :
    b4_10bbbbb_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_3 :
    b4_10bbbbb_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_4 :
    b4_10bbbbb_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_5 :
    b4_10bbbbb_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_6 :
    b4_10bbbbb_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_7 :
    b4_10bbbbb_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_8 :
    b4_10bbbbb_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_9 :
    b4_10bbbbb_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_10 :
    b4_10bbbbb_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_11 :
    b4_10bbbbb_odBoxOk 15
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_12 :
    b4_10bbbbb_odBoxOk 15
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_13 :
    b4_10bbbbb_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_14 :
    b4_10bbbbb_odBoxOk 15
      ⟨40, 41, 2, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_15 :
    b4_10bbbbb_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_16 :
    b4_10bbbbb_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_17 :
    b4_10bbbbb_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_18 :
    b4_10bbbbb_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_19 :
    b4_10bbbbb_odBoxOk 15
      ⟨45, 47, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_20 :
    b4_10bbbbb_odBoxOk 15
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_21 :
    b4_10bbbbb_odBoxOk 15
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_22 :
    b4_10bbbbb_odBoxOk 15
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_23 :
    b4_10bbbbb_odBoxOk 15
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_24 :
    b4_10bbbbb_odBoxOk 15
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_25 :
    b4_10bbbbb_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_26 :
    b4_10bbbbb_odBoxOk 15
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_27 :
    b4_10bbbbb_odBoxOk 15
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_28 :
    b4_10bbbbb_odBoxOk 15
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_29 :
    b4_10bbbbb_odBoxOk 15
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_30 :
    b4_10bbbbb_odBoxOk 15
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_31 :
    b4_10bbbbb_odBoxOk 15
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_32 :
    b4_10bbbbb_odBoxOk 15
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_33 :
    b4_10bbbbb_odBoxOk 15
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_34 :
    b4_10bbbbb_odBoxOk 15
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od15_35 :
    b4_10bbbbb_odBoxOk 15
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 15
      48 1 16 1 b4_10bbbbb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od15_35 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
