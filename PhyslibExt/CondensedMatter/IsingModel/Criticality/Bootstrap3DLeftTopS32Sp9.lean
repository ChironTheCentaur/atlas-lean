/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 9 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..46]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp42_0 :
    ltS32_boxOk 42 ⟨344, 345, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_1 :
    ltS32_boxOk 42 ⟨345, 346, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_2 :
    ltS32_boxOk 42 ⟨173, 174, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_3 :
    ltS32_boxOk 42 ⟨174, 175, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_4 :
    ltS32_boxOk 42 ⟨175, 176, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_5 :
    ltS32_boxOk 42 ⟨176, 177, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_6 :
    ltS32_boxOk 42 ⟨177, 178, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_7 :
    ltS32_boxOk 42 ⟨178, 179, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_8 :
    ltS32_boxOk 42 ⟨179, 180, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_9 :
    ltS32_boxOk 42 ⟨90, 91, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_10 :
    ltS32_boxOk 42 ⟨91, 92, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_11 :
    ltS32_boxOk 42 ⟨92, 93, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_12 :
    ltS32_boxOk 42 ⟨93, 94, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_13 :
    ltS32_boxOk 42 ⟨94, 95, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_14 :
    ltS32_boxOk 42 ⟨95, 96, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_15 :
    ltS32_boxOk 42 ⟨96, 97, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_16 :
    ltS32_boxOk 42 ⟨97, 98, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_17 :
    ltS32_boxOk 42 ⟨98, 99, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_18 :
    ltS32_boxOk 42 ⟨99, 100, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_19 :
    ltS32_boxOk 42 ⟨100, 101, 2, 11, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_20 :
    ltS32_boxOk 42 ⟨101, 102, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_21 :
    ltS32_boxOk 42 ⟨102, 103, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_22 :
    ltS32_boxOk 42 ⟨103, 104, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_23 :
    ltS32_boxOk 42 ⟨104, 105, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_24 :
    ltS32_boxOk 42 ⟨105, 106, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_25 :
    ltS32_boxOk 42 ⟨106, 107, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_26 :
    ltS32_boxOk 42 ⟨107, 108, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_27 :
    ltS32_boxOk 42 ⟨108, 109, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_28 :
    ltS32_boxOk 42 ⟨109, 110, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_29 :
    ltS32_boxOk 42 ⟨110, 111, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_30 :
    ltS32_boxOk 42 ⟨111, 112, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_31 :
    ltS32_boxOk 42 ⟨56, 57, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_32 :
    ltS32_boxOk 42 ⟨57, 58, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_33 :
    ltS32_boxOk 42 ⟨58, 59, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_34 :
    ltS32_boxOk 42 ⟨59, 60, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_35 :
    ltS32_boxOk 42 ⟨60, 61, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_36 :
    ltS32_boxOk 42 ⟨61, 62, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_37 :
    ltS32_boxOk 42 ⟨62, 63, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_38 :
    ltS32_boxOk 42 ⟨63, 64, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_39 :
    ltS32_boxOk 42 ⟨64, 65, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_40 :
    ltS32_boxOk 42 ⟨65, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_41 :
    ltS32_boxOk 42 ⟨66, 68, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_42 :
    ltS32_boxOk 42 ⟨68, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp42_43 :
    ltS32_boxOk 42 ⟨70, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      42 72 1 43 1 ltS32_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp42_43 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp44_0 :
    ltS32_boxOk 44 ⟨360, 361, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_1 :
    ltS32_boxOk 44 ⟨361, 362, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_2 :
    ltS32_boxOk 44 ⟨181, 182, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_3 :
    ltS32_boxOk 44 ⟨182, 183, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_4 :
    ltS32_boxOk 44 ⟨183, 184, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_5 :
    ltS32_boxOk 44 ⟨184, 185, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_6 :
    ltS32_boxOk 44 ⟨185, 186, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_7 :
    ltS32_boxOk 44 ⟨186, 187, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_8 :
    ltS32_boxOk 44 ⟨187, 188, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_9 :
    ltS32_boxOk 44 ⟨94, 95, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_10 :
    ltS32_boxOk 44 ⟨95, 96, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_11 :
    ltS32_boxOk 44 ⟨96, 97, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_12 :
    ltS32_boxOk 44 ⟨97, 98, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_13 :
    ltS32_boxOk 44 ⟨98, 99, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_14 :
    ltS32_boxOk 44 ⟨99, 100, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_15 :
    ltS32_boxOk 44 ⟨100, 101, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_16 :
    ltS32_boxOk 44 ⟨101, 102, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_17 :
    ltS32_boxOk 44 ⟨102, 103, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_18 :
    ltS32_boxOk 44 ⟨103, 104, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_19 :
    ltS32_boxOk 44 ⟨104, 105, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_20 :
    ltS32_boxOk 44 ⟨105, 106, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_21 :
    ltS32_boxOk 44 ⟨106, 107, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_22 :
    ltS32_boxOk 44 ⟨107, 108, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_23 :
    ltS32_boxOk 44 ⟨108, 109, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_24 :
    ltS32_boxOk 44 ⟨109, 110, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_25 :
    ltS32_boxOk 44 ⟨110, 111, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_26 :
    ltS32_boxOk 44 ⟨111, 112, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_27 :
    ltS32_boxOk 44 ⟨112, 113, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_28 :
    ltS32_boxOk 44 ⟨113, 114, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_29 :
    ltS32_boxOk 44 ⟨114, 115, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_30 :
    ltS32_boxOk 44 ⟨115, 116, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_31 :
    ltS32_boxOk 44 ⟨58, 59, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_32 :
    ltS32_boxOk 44 ⟨59, 60, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_33 :
    ltS32_boxOk 44 ⟨60, 61, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_34 :
    ltS32_boxOk 44 ⟨61, 62, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_35 :
    ltS32_boxOk 44 ⟨62, 63, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_36 :
    ltS32_boxOk 44 ⟨63, 64, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_37 :
    ltS32_boxOk 44 ⟨64, 65, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_38 :
    ltS32_boxOk 44 ⟨65, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_39 :
    ltS32_boxOk 44 ⟨66, 67, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_40 :
    ltS32_boxOk 44 ⟨67, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_41 :
    ltS32_boxOk 44 ⟨68, 70, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp44_42 :
    ltS32_boxOk 44 ⟨70, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      44 72 1 45 1 ltS32_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp44_42 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp46_0 :
    ltS32_boxOk 46 ⟨376, 377, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_1 :
    ltS32_boxOk 46 ⟨377, 378, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_2 :
    ltS32_boxOk 46 ⟨189, 190, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_3 :
    ltS32_boxOk 46 ⟨190, 191, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_4 :
    ltS32_boxOk 46 ⟨191, 192, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_5 :
    ltS32_boxOk 46 ⟨192, 193, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_6 :
    ltS32_boxOk 46 ⟨193, 194, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_7 :
    ltS32_boxOk 46 ⟨194, 195, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_8 :
    ltS32_boxOk 46 ⟨195, 196, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_9 :
    ltS32_boxOk 46 ⟨98, 99, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_10 :
    ltS32_boxOk 46 ⟨99, 100, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_11 :
    ltS32_boxOk 46 ⟨100, 101, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_12 :
    ltS32_boxOk 46 ⟨101, 102, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_13 :
    ltS32_boxOk 46 ⟨102, 103, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_14 :
    ltS32_boxOk 46 ⟨103, 104, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_15 :
    ltS32_boxOk 46 ⟨104, 105, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_16 :
    ltS32_boxOk 46 ⟨105, 106, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_17 :
    ltS32_boxOk 46 ⟨106, 107, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_18 :
    ltS32_boxOk 46 ⟨107, 108, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_19 :
    ltS32_boxOk 46 ⟨108, 109, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_20 :
    ltS32_boxOk 46 ⟨109, 110, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_21 :
    ltS32_boxOk 46 ⟨110, 111, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_22 :
    ltS32_boxOk 46 ⟨111, 112, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_23 :
    ltS32_boxOk 46 ⟨112, 113, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_24 :
    ltS32_boxOk 46 ⟨113, 114, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_25 :
    ltS32_boxOk 46 ⟨114, 115, 2, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_26 :
    ltS32_boxOk 46 ⟨115, 116, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_27 :
    ltS32_boxOk 46 ⟨116, 117, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_28 :
    ltS32_boxOk 46 ⟨117, 118, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_29 :
    ltS32_boxOk 46 ⟨118, 119, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_30 :
    ltS32_boxOk 46 ⟨119, 120, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_31 :
    ltS32_boxOk 46 ⟨60, 61, 1, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_32 :
    ltS32_boxOk 46 ⟨61, 62, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_33 :
    ltS32_boxOk 46 ⟨62, 63, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_34 :
    ltS32_boxOk 46 ⟨63, 64, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_35 :
    ltS32_boxOk 46 ⟨64, 65, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_36 :
    ltS32_boxOk 46 ⟨65, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_37 :
    ltS32_boxOk 46 ⟨66, 67, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_38 :
    ltS32_boxOk 46 ⟨67, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_39 :
    ltS32_boxOk 46 ⟨68, 69, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_40 :
    ltS32_boxOk 46 ⟨69, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_41 :
    ltS32_boxOk 46 ⟨70, 71, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp46_42 :
    ltS32_boxOk 46 ⟨71, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      46 72 1 47 1 ltS32_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp46_42 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
