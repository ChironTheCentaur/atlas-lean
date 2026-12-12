/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabaCore

/-!
# Mixed Odd Chunk 12 for `[0.515,0.51525]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..16]` for `m8b_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaba_od13_0 :
    m8b_15bbaba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_1 :
    m8b_15bbaba_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_2 :
    m8b_15bbaba_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_3 :
    m8b_15bbaba_odBoxOk 13
      ⟨59, 60, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_4 :
    m8b_15bbaba_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_5 :
    m8b_15bbaba_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_6 :
    m8b_15bbaba_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_7 :
    m8b_15bbaba_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_8 :
    m8b_15bbaba_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_9 :
    m8b_15bbaba_odBoxOk 13
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_10 :
    m8b_15bbaba_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_11 :
    m8b_15bbaba_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_12 :
    m8b_15bbaba_odBoxOk 13
      ⟨68, 69, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_13 :
    m8b_15bbaba_odBoxOk 13
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_14 :
    m8b_15bbaba_odBoxOk 13
      ⟨35, 36, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_15 :
    m8b_15bbaba_odBoxOk 13
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_16 :
    m8b_15bbaba_odBoxOk 13
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_17 :
    m8b_15bbaba_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_18 :
    m8b_15bbaba_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_19 :
    m8b_15bbaba_odBoxOk 13
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_20 :
    m8b_15bbaba_odBoxOk 13
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_21 :
    m8b_15bbaba_odBoxOk 13
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_22 :
    m8b_15bbaba_odBoxOk 13
      ⟨43, 45, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_23 :
    m8b_15bbaba_odBoxOk 13
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_24 :
    m8b_15bbaba_odBoxOk 13
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_25 :
    m8b_15bbaba_odBoxOk 13
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_26 :
    m8b_15bbaba_odBoxOk 13
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_27 :
    m8b_15bbaba_odBoxOk 13
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_28 :
    m8b_15bbaba_odBoxOk 13
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_29 :
    m8b_15bbaba_odBoxOk 13
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_30 :
    m8b_15bbaba_odBoxOk 13
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_31 :
    m8b_15bbaba_odBoxOk 13
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_32 :
    m8b_15bbaba_odBoxOk 13
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_33 :
    m8b_15bbaba_odBoxOk 13
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_34 :
    m8b_15bbaba_odBoxOk 13
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_35 :
    m8b_15bbaba_odBoxOk 13
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_36 :
    m8b_15bbaba_odBoxOk 13
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_37 :
    m8b_15bbaba_odBoxOk 13
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_38 :
    m8b_15bbaba_odBoxOk 13
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od13_39 :
    m8b_15bbaba_odBoxOk 13
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 13
      48 1 14 1 m8b_15bbaba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od13_39 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od14_0 :
    m8b_15bbaba_odBoxOk 14
      ⟨120, 121, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_1 :
    m8b_15bbaba_odBoxOk 14
      ⟨121, 122, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_2 :
    m8b_15bbaba_odBoxOk 14
      ⟨122, 123, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_3 :
    m8b_15bbaba_odBoxOk 14
      ⟨123, 124, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_4 :
    m8b_15bbaba_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_5 :
    m8b_15bbaba_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_6 :
    m8b_15bbaba_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_7 :
    m8b_15bbaba_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_8 :
    m8b_15bbaba_odBoxOk 14
      ⟨66, 67, 4, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_9 :
    m8b_15bbaba_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_10 :
    m8b_15bbaba_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_11 :
    m8b_15bbaba_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_12 :
    m8b_15bbaba_odBoxOk 14
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_13 :
    m8b_15bbaba_odBoxOk 14
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_14 :
    m8b_15bbaba_odBoxOk 14
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_15 :
    m8b_15bbaba_odBoxOk 14
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_16 :
    m8b_15bbaba_odBoxOk 14
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_17 :
    m8b_15bbaba_odBoxOk 14
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_18 :
    m8b_15bbaba_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_19 :
    m8b_15bbaba_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_20 :
    m8b_15bbaba_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_21 :
    m8b_15bbaba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_22 :
    m8b_15bbaba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_23 :
    m8b_15bbaba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_24 :
    m8b_15bbaba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_25 :
    m8b_15bbaba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_26 :
    m8b_15bbaba_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_27 :
    m8b_15bbaba_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_28 :
    m8b_15bbaba_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_29 :
    m8b_15bbaba_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_30 :
    m8b_15bbaba_odBoxOk 14
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_31 :
    m8b_15bbaba_odBoxOk 14
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_32 :
    m8b_15bbaba_odBoxOk 14
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_33 :
    m8b_15bbaba_odBoxOk 14
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_34 :
    m8b_15bbaba_odBoxOk 14
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_35 :
    m8b_15bbaba_odBoxOk 14
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_36 :
    m8b_15bbaba_odBoxOk 14
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_37 :
    m8b_15bbaba_odBoxOk 14
      ⟨59, 61, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_38 :
    m8b_15bbaba_odBoxOk 14
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_39 :
    m8b_15bbaba_odBoxOk 14
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_40 :
    m8b_15bbaba_odBoxOk 14
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_41 :
    m8b_15bbaba_odBoxOk 14
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_42 :
    m8b_15bbaba_odBoxOk 14
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_43 :
    m8b_15bbaba_odBoxOk 14
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_44 :
    m8b_15bbaba_odBoxOk 14
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_45 :
    m8b_15bbaba_odBoxOk 14
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_46 :
    m8b_15bbaba_odBoxOk 14
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_47 :
    m8b_15bbaba_odBoxOk 14
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_48 :
    m8b_15bbaba_odBoxOk 14
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_49 :
    m8b_15bbaba_odBoxOk 14
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_50 :
    m8b_15bbaba_odBoxOk 14
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_51 :
    m8b_15bbaba_odBoxOk 14
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_52 :
    m8b_15bbaba_odBoxOk 14
      ⟨89, 91, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_53 :
    m8b_15bbaba_odBoxOk 14
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od14_54 :
    m8b_15bbaba_odBoxOk 14
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 14
      48 1 15 1 m8b_15bbaba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od14_54 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od15_0 :
    m8b_15bbaba_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_1 :
    m8b_15bbaba_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_2 :
    m8b_15bbaba_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_3 :
    m8b_15bbaba_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_4 :
    m8b_15bbaba_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_5 :
    m8b_15bbaba_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_6 :
    m8b_15bbaba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_7 :
    m8b_15bbaba_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_8 :
    m8b_15bbaba_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_9 :
    m8b_15bbaba_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_10 :
    m8b_15bbaba_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_11 :
    m8b_15bbaba_odBoxOk 15
      ⟨75, 76, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_12 :
    m8b_15bbaba_odBoxOk 15
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_13 :
    m8b_15bbaba_odBoxOk 15
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_14 :
    m8b_15bbaba_odBoxOk 15
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_15 :
    m8b_15bbaba_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_16 :
    m8b_15bbaba_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_17 :
    m8b_15bbaba_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_18 :
    m8b_15bbaba_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_19 :
    m8b_15bbaba_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_20 :
    m8b_15bbaba_odBoxOk 15
      ⟨23, 24, 1, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_21 :
    m8b_15bbaba_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_22 :
    m8b_15bbaba_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_23 :
    m8b_15bbaba_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_24 :
    m8b_15bbaba_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_25 :
    m8b_15bbaba_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_26 :
    m8b_15bbaba_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_27 :
    m8b_15bbaba_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_28 :
    m8b_15bbaba_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_29 :
    m8b_15bbaba_odBoxOk 15
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_30 :
    m8b_15bbaba_odBoxOk 15
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_31 :
    m8b_15bbaba_odBoxOk 15
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_32 :
    m8b_15bbaba_odBoxOk 15
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_33 :
    m8b_15bbaba_odBoxOk 15
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_34 :
    m8b_15bbaba_odBoxOk 15
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_35 :
    m8b_15bbaba_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od15_36 :
    m8b_15bbaba_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 15
      48 1 16 1 m8b_15bbaba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od15_36 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaba_od16_0 :
    m8b_15bbaba_odBoxOk 16
      ⟨136, 137, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_1 :
    m8b_15bbaba_odBoxOk 16
      ⟨137, 139, 8, 31, 7, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_2 :
    m8b_15bbaba_odBoxOk 16
      ⟨139, 141, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_3 :
    m8b_15bbaba_odBoxOk 16
      ⟨141, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_4 :
    m8b_15bbaba_odBoxOk 16
      ⟨143, 145, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_5 :
    m8b_15bbaba_odBoxOk 16
      ⟨145, 147, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_6 :
    m8b_15bbaba_odBoxOk 16
      ⟨147, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_7 :
    m8b_15bbaba_odBoxOk 16
      ⟨149, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_8 :
    m8b_15bbaba_odBoxOk 16
      ⟨151, 155, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_9 :
    m8b_15bbaba_odBoxOk 16
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_10 :
    m8b_15bbaba_odBoxOk 16
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_11 :
    m8b_15bbaba_odBoxOk 16
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_12 :
    m8b_15bbaba_odBoxOk 16
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_13 :
    m8b_15bbaba_odBoxOk 16
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_14 :
    m8b_15bbaba_odBoxOk 16
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_15 :
    m8b_15bbaba_odBoxOk 16
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_16 :
    m8b_15bbaba_odBoxOk 16
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_17 :
    m8b_15bbaba_odBoxOk 16
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_18 :
    m8b_15bbaba_odBoxOk 16
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_19 :
    m8b_15bbaba_odBoxOk 16
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_20 :
    m8b_15bbaba_odBoxOk 16
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_21 :
    m8b_15bbaba_odBoxOk 16
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_22 :
    m8b_15bbaba_odBoxOk 16
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_23 :
    m8b_15bbaba_odBoxOk 16
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_24 :
    m8b_15bbaba_odBoxOk 16
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_25 :
    m8b_15bbaba_odBoxOk 16
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_26 :
    m8b_15bbaba_odBoxOk 16
      ⟨223, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_27 :
    m8b_15bbaba_odBoxOk 16
      ⟨227, 231, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_28 :
    m8b_15bbaba_odBoxOk 16
      ⟨231, 239, 8, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_29 :
    m8b_15bbaba_odBoxOk 16
      ⟨239, 247, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_30 :
    m8b_15bbaba_odBoxOk 16
      ⟨247, 255, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_31 :
    m8b_15bbaba_odBoxOk 16
      ⟨255, 263, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_32 :
    m8b_15bbaba_odBoxOk 16
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_33 :
    m8b_15bbaba_odBoxOk 16
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_34 :
    m8b_15bbaba_odBoxOk 16
      ⟨279, 287, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_35 :
    m8b_15bbaba_odBoxOk 16
      ⟨287, 295, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_36 :
    m8b_15bbaba_odBoxOk 16
      ⟨295, 303, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_37 :
    m8b_15bbaba_odBoxOk 16
      ⟨303, 311, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_38 :
    m8b_15bbaba_odBoxOk 16
      ⟨311, 319, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_39 :
    m8b_15bbaba_odBoxOk 16
      ⟨319, 327, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_40 :
    m8b_15bbaba_odBoxOk 16
      ⟨327, 335, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_41 :
    m8b_15bbaba_odBoxOk 16
      ⟨335, 343, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_42 :
    m8b_15bbaba_odBoxOk 16
      ⟨343, 351, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_43 :
    m8b_15bbaba_odBoxOk 16
      ⟨351, 359, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_44 :
    m8b_15bbaba_odBoxOk 16
      ⟨359, 367, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_45 :
    m8b_15bbaba_odBoxOk 16
      ⟨367, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od16_46 :
    m8b_15bbaba_odBoxOk 16
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_15bbaba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 16
      48 1 17 1 m8b_15bbaba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od16_46 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
