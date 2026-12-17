/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 7 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [42..50]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp42_0 :
    ltS33_boxOk 42 ⟨344, 345, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_1 :
    ltS33_boxOk 42 ⟨345, 346, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_2 :
    ltS33_boxOk 42 ⟨173, 174, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_3 :
    ltS33_boxOk 42 ⟨174, 175, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_4 :
    ltS33_boxOk 42 ⟨175, 176, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_5 :
    ltS33_boxOk 42 ⟨176, 177, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_6 :
    ltS33_boxOk 42 ⟨177, 178, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_7 :
    ltS33_boxOk 42 ⟨178, 179, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_8 :
    ltS33_boxOk 42 ⟨179, 180, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_9 :
    ltS33_boxOk 42 ⟨90, 91, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_10 :
    ltS33_boxOk 42 ⟨91, 92, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_11 :
    ltS33_boxOk 42 ⟨92, 93, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_12 :
    ltS33_boxOk 42 ⟨93, 94, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_13 :
    ltS33_boxOk 42 ⟨94, 95, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_14 :
    ltS33_boxOk 42 ⟨95, 96, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_15 :
    ltS33_boxOk 42 ⟨96, 97, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_16 :
    ltS33_boxOk 42 ⟨97, 98, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_17 :
    ltS33_boxOk 42 ⟨98, 99, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_18 :
    ltS33_boxOk 42 ⟨99, 100, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_19 :
    ltS33_boxOk 42 ⟨100, 101, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_20 :
    ltS33_boxOk 42 ⟨101, 102, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_21 :
    ltS33_boxOk 42 ⟨102, 103, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_22 :
    ltS33_boxOk 42 ⟨103, 104, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_23 :
    ltS33_boxOk 42 ⟨104, 105, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_24 :
    ltS33_boxOk 42 ⟨105, 106, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_25 :
    ltS33_boxOk 42 ⟨106, 107, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_26 :
    ltS33_boxOk 42 ⟨107, 108, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_27 :
    ltS33_boxOk 42 ⟨108, 109, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_28 :
    ltS33_boxOk 42 ⟨109, 110, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_29 :
    ltS33_boxOk 42 ⟨110, 111, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_30 :
    ltS33_boxOk 42 ⟨111, 112, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_31 :
    ltS33_boxOk 42 ⟨56, 57, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_32 :
    ltS33_boxOk 42 ⟨57, 58, 1, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_33 :
    ltS33_boxOk 42 ⟨58, 59, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_34 :
    ltS33_boxOk 42 ⟨59, 60, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_35 :
    ltS33_boxOk 42 ⟨60, 61, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_36 :
    ltS33_boxOk 42 ⟨61, 62, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_37 :
    ltS33_boxOk 42 ⟨62, 63, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_38 :
    ltS33_boxOk 42 ⟨63, 64, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_39 :
    ltS33_boxOk 42 ⟨64, 65, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_40 :
    ltS33_boxOk 42 ⟨65, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_41 :
    ltS33_boxOk 42 ⟨66, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_42 :
    ltS33_boxOk 42 ⟨68, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp42_43 :
    ltS33_boxOk 42 ⟨70, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp42_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      42 72 1 43 1 ltS33_sp42_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp42_43 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp44_0 :
    ltS33_boxOk 44 ⟨360, 361, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_1 :
    ltS33_boxOk 44 ⟨361, 362, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_2 :
    ltS33_boxOk 44 ⟨181, 182, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_3 :
    ltS33_boxOk 44 ⟨182, 183, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_4 :
    ltS33_boxOk 44 ⟨183, 184, 4, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_5 :
    ltS33_boxOk 44 ⟨184, 185, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_6 :
    ltS33_boxOk 44 ⟨185, 186, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_7 :
    ltS33_boxOk 44 ⟨186, 187, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_8 :
    ltS33_boxOk 44 ⟨187, 188, 4, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_9 :
    ltS33_boxOk 44 ⟨94, 95, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_10 :
    ltS33_boxOk 44 ⟨95, 96, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_11 :
    ltS33_boxOk 44 ⟨96, 97, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_12 :
    ltS33_boxOk 44 ⟨97, 98, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_13 :
    ltS33_boxOk 44 ⟨98, 99, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_14 :
    ltS33_boxOk 44 ⟨99, 100, 2, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_15 :
    ltS33_boxOk 44 ⟨100, 101, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_16 :
    ltS33_boxOk 44 ⟨101, 102, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_17 :
    ltS33_boxOk 44 ⟨102, 103, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_18 :
    ltS33_boxOk 44 ⟨103, 104, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_19 :
    ltS33_boxOk 44 ⟨104, 105, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_20 :
    ltS33_boxOk 44 ⟨105, 106, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_21 :
    ltS33_boxOk 44 ⟨106, 107, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_22 :
    ltS33_boxOk 44 ⟨107, 108, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_23 :
    ltS33_boxOk 44 ⟨108, 109, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_24 :
    ltS33_boxOk 44 ⟨109, 110, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_25 :
    ltS33_boxOk 44 ⟨110, 111, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_26 :
    ltS33_boxOk 44 ⟨111, 112, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_27 :
    ltS33_boxOk 44 ⟨112, 113, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_28 :
    ltS33_boxOk 44 ⟨113, 114, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_29 :
    ltS33_boxOk 44 ⟨114, 115, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_30 :
    ltS33_boxOk 44 ⟨115, 116, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_31 :
    ltS33_boxOk 44 ⟨58, 59, 1, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_32 :
    ltS33_boxOk 44 ⟨59, 60, 1, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_33 :
    ltS33_boxOk 44 ⟨60, 61, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_34 :
    ltS33_boxOk 44 ⟨61, 62, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_35 :
    ltS33_boxOk 44 ⟨62, 63, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_36 :
    ltS33_boxOk 44 ⟨63, 64, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_37 :
    ltS33_boxOk 44 ⟨64, 65, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_38 :
    ltS33_boxOk 44 ⟨65, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_39 :
    ltS33_boxOk 44 ⟨66, 67, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_40 :
    ltS33_boxOk 44 ⟨67, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_41 :
    ltS33_boxOk 44 ⟨68, 70, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp44_42 :
    ltS33_boxOk 44 ⟨70, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      44 72 1 45 1 ltS33_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp44_42 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp46_0 :
    ltS33_boxOk 46 ⟨376, 377, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_1 :
    ltS33_boxOk 46 ⟨377, 378, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_2 :
    ltS33_boxOk 46 ⟨189, 190, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_3 :
    ltS33_boxOk 46 ⟨190, 191, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_4 :
    ltS33_boxOk 46 ⟨191, 192, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_5 :
    ltS33_boxOk 46 ⟨192, 193, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_6 :
    ltS33_boxOk 46 ⟨193, 194, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_7 :
    ltS33_boxOk 46 ⟨194, 195, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_8 :
    ltS33_boxOk 46 ⟨195, 196, 4, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_9 :
    ltS33_boxOk 46 ⟨98, 99, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_10 :
    ltS33_boxOk 46 ⟨99, 100, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_11 :
    ltS33_boxOk 46 ⟨100, 101, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_12 :
    ltS33_boxOk 46 ⟨101, 102, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_13 :
    ltS33_boxOk 46 ⟨102, 103, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_14 :
    ltS33_boxOk 46 ⟨103, 104, 2, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_15 :
    ltS33_boxOk 46 ⟨104, 105, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_16 :
    ltS33_boxOk 46 ⟨105, 106, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_17 :
    ltS33_boxOk 46 ⟨106, 107, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_18 :
    ltS33_boxOk 46 ⟨107, 108, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_19 :
    ltS33_boxOk 46 ⟨108, 109, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_20 :
    ltS33_boxOk 46 ⟨109, 110, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_21 :
    ltS33_boxOk 46 ⟨110, 111, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_22 :
    ltS33_boxOk 46 ⟨111, 112, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_23 :
    ltS33_boxOk 46 ⟨112, 113, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_24 :
    ltS33_boxOk 46 ⟨113, 114, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_25 :
    ltS33_boxOk 46 ⟨114, 115, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_26 :
    ltS33_boxOk 46 ⟨115, 116, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_27 :
    ltS33_boxOk 46 ⟨116, 117, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_28 :
    ltS33_boxOk 46 ⟨117, 118, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_29 :
    ltS33_boxOk 46 ⟨118, 119, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_30 :
    ltS33_boxOk 46 ⟨119, 120, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_31 :
    ltS33_boxOk 46 ⟨60, 61, 1, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_32 :
    ltS33_boxOk 46 ⟨61, 62, 1, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_33 :
    ltS33_boxOk 46 ⟨62, 63, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_34 :
    ltS33_boxOk 46 ⟨63, 64, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_35 :
    ltS33_boxOk 46 ⟨64, 65, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_36 :
    ltS33_boxOk 46 ⟨65, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_37 :
    ltS33_boxOk 46 ⟨66, 67, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_38 :
    ltS33_boxOk 46 ⟨67, 68, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_39 :
    ltS33_boxOk 46 ⟨68, 69, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_40 :
    ltS33_boxOk 46 ⟨69, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_41 :
    ltS33_boxOk 46 ⟨70, 71, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp46_42 :
    ltS33_boxOk 46 ⟨71, 72, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp46_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      46 72 1 47 1 ltS33_sp46_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp46_42 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp48_0 :
    ltS33_boxOk 48 ⟨392, 393, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_1 :
    ltS33_boxOk 48 ⟨393, 394, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_2 :
    ltS33_boxOk 48 ⟨197, 198, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_3 :
    ltS33_boxOk 48 ⟨198, 199, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_4 :
    ltS33_boxOk 48 ⟨199, 200, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_5 :
    ltS33_boxOk 48 ⟨200, 201, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_6 :
    ltS33_boxOk 48 ⟨201, 202, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_7 :
    ltS33_boxOk 48 ⟨202, 203, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_8 :
    ltS33_boxOk 48 ⟨203, 204, 4, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_9 :
    ltS33_boxOk 48 ⟨102, 103, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_10 :
    ltS33_boxOk 48 ⟨103, 104, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_11 :
    ltS33_boxOk 48 ⟨104, 105, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_12 :
    ltS33_boxOk 48 ⟨105, 106, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_13 :
    ltS33_boxOk 48 ⟨106, 107, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_14 :
    ltS33_boxOk 48 ⟨107, 108, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_15 :
    ltS33_boxOk 48 ⟨108, 109, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_16 :
    ltS33_boxOk 48 ⟨109, 110, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_17 :
    ltS33_boxOk 48 ⟨110, 111, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_18 :
    ltS33_boxOk 48 ⟨111, 112, 2, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_19 :
    ltS33_boxOk 48 ⟨112, 113, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_20 :
    ltS33_boxOk 48 ⟨113, 114, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_21 :
    ltS33_boxOk 48 ⟨114, 115, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_22 :
    ltS33_boxOk 48 ⟨115, 116, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_23 :
    ltS33_boxOk 48 ⟨116, 117, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_24 :
    ltS33_boxOk 48 ⟨117, 118, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_25 :
    ltS33_boxOk 48 ⟨118, 119, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_26 :
    ltS33_boxOk 48 ⟨119, 120, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_27 :
    ltS33_boxOk 48 ⟨120, 121, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_28 :
    ltS33_boxOk 48 ⟨121, 122, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_29 :
    ltS33_boxOk 48 ⟨122, 123, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_30 :
    ltS33_boxOk 48 ⟨123, 124, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_31 :
    ltS33_boxOk 48 ⟨124, 125, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_32 :
    ltS33_boxOk 48 ⟨125, 127, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_33 :
    ltS33_boxOk 48 ⟨127, 129, 2, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_34 :
    ltS33_boxOk 48 ⟨129, 131, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_35 :
    ltS33_boxOk 48 ⟨131, 133, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_36 :
    ltS33_boxOk 48 ⟨133, 135, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_37 :
    ltS33_boxOk 48 ⟨135, 137, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_38 :
    ltS33_boxOk 48 ⟨137, 139, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_39 :
    ltS33_boxOk 48 ⟨139, 141, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp48_40 :
    ltS33_boxOk 48 ⟨141, 144, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp48_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      48 72 1 49 1 ltS33_sp48_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp48_40 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp50_0 :
    ltS33_boxOk 50 ⟨408, 409, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_1 :
    ltS33_boxOk 50 ⟨409, 410, 8, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_2 :
    ltS33_boxOk 50 ⟨205, 206, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_3 :
    ltS33_boxOk 50 ⟨206, 207, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_4 :
    ltS33_boxOk 50 ⟨207, 208, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_5 :
    ltS33_boxOk 50 ⟨208, 209, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_6 :
    ltS33_boxOk 50 ⟨209, 210, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_7 :
    ltS33_boxOk 50 ⟨210, 211, 4, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_8 :
    ltS33_boxOk 50 ⟨211, 213, 4, 10, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_9 :
    ltS33_boxOk 50 ⟨213, 215, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_10 :
    ltS33_boxOk 50 ⟨215, 217, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_11 :
    ltS33_boxOk 50 ⟨217, 219, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_12 :
    ltS33_boxOk 50 ⟨219, 221, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_13 :
    ltS33_boxOk 50 ⟨221, 223, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_14 :
    ltS33_boxOk 50 ⟨223, 225, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_15 :
    ltS33_boxOk 50 ⟨225, 227, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_16 :
    ltS33_boxOk 50 ⟨227, 229, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_17 :
    ltS33_boxOk 50 ⟨229, 231, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_18 :
    ltS33_boxOk 50 ⟨231, 233, 4, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_19 :
    ltS33_boxOk 50 ⟨233, 235, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_20 :
    ltS33_boxOk 50 ⟨235, 237, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_21 :
    ltS33_boxOk 50 ⟨237, 239, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_22 :
    ltS33_boxOk 50 ⟨239, 241, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_23 :
    ltS33_boxOk 50 ⟨241, 243, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_24 :
    ltS33_boxOk 50 ⟨243, 245, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_25 :
    ltS33_boxOk 50 ⟨245, 247, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_26 :
    ltS33_boxOk 50 ⟨247, 249, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_27 :
    ltS33_boxOk 50 ⟨249, 251, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_28 :
    ltS33_boxOk 50 ⟨251, 253, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_29 :
    ltS33_boxOk 50 ⟨253, 255, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_30 :
    ltS33_boxOk 50 ⟨255, 257, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_31 :
    ltS33_boxOk 50 ⟨257, 261, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_32 :
    ltS33_boxOk 50 ⟨261, 265, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_33 :
    ltS33_boxOk 50 ⟨265, 269, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_34 :
    ltS33_boxOk 50 ⟨269, 273, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_35 :
    ltS33_boxOk 50 ⟨273, 277, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_36 :
    ltS33_boxOk 50 ⟨277, 281, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_37 :
    ltS33_boxOk 50 ⟨562, 569, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp50_38 :
    ltS33_boxOk 50 ⟨569, 576, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      50 72 1 51 1 ltS33_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp50_38 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
