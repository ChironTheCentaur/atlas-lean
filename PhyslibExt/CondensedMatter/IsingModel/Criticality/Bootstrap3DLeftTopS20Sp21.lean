/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 21 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [44..44]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp44_0 :
    ltS20_boxOk 44 ⟨720, 721, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_1 :
    ltS20_boxOk 44 ⟨721, 722, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_2 :
    ltS20_boxOk 44 ⟨722, 723, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_3 :
    ltS20_boxOk 44 ⟨723, 724, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_4 :
    ltS20_boxOk 44 ⟨724, 725, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_5 :
    ltS20_boxOk 44 ⟨725, 726, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_6 :
    ltS20_boxOk 44 ⟨726, 727, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_7 :
    ltS20_boxOk 44 ⟨727, 728, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_8 :
    ltS20_boxOk 44 ⟨728, 729, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_9 :
    ltS20_boxOk 44 ⟨729, 730, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_10 :
    ltS20_boxOk 44 ⟨730, 731, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_11 :
    ltS20_boxOk 44 ⟨731, 732, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_12 :
    ltS20_boxOk 44 ⟨732, 733, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_13 :
    ltS20_boxOk 44 ⟨733, 734, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_14 :
    ltS20_boxOk 44 ⟨734, 735, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_15 :
    ltS20_boxOk 44 ⟨735, 736, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_16 :
    ltS20_boxOk 44 ⟨368, 369, 8, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_17 :
    ltS20_boxOk 44 ⟨369, 370, 8, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_18 :
    ltS20_boxOk 44 ⟨370, 371, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_19 :
    ltS20_boxOk 44 ⟨371, 372, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_20 :
    ltS20_boxOk 44 ⟨372, 373, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_21 :
    ltS20_boxOk 44 ⟨373, 374, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_22 :
    ltS20_boxOk 44 ⟨374, 375, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_23 :
    ltS20_boxOk 44 ⟨375, 376, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_24 :
    ltS20_boxOk 44 ⟨376, 377, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_25 :
    ltS20_boxOk 44 ⟨377, 378, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_26 :
    ltS20_boxOk 44 ⟨378, 379, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_27 :
    ltS20_boxOk 44 ⟨379, 380, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_28 :
    ltS20_boxOk 44 ⟨380, 381, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_29 :
    ltS20_boxOk 44 ⟨381, 382, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_30 :
    ltS20_boxOk 44 ⟨382, 383, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_31 :
    ltS20_boxOk 44 ⟨383, 384, 8, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_32 :
    ltS20_boxOk 44 ⟨384, 385, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_33 :
    ltS20_boxOk 44 ⟨385, 386, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_34 :
    ltS20_boxOk 44 ⟨386, 387, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_35 :
    ltS20_boxOk 44 ⟨387, 388, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_36 :
    ltS20_boxOk 44 ⟨388, 389, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_37 :
    ltS20_boxOk 44 ⟨389, 390, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_38 :
    ltS20_boxOk 44 ⟨390, 391, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_39 :
    ltS20_boxOk 44 ⟨391, 392, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_40 :
    ltS20_boxOk 44 ⟨392, 393, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_41 :
    ltS20_boxOk 44 ⟨393, 395, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_42 :
    ltS20_boxOk 44 ⟨395, 397, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_43 :
    ltS20_boxOk 44 ⟨397, 399, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_44 :
    ltS20_boxOk 44 ⟨399, 401, 8, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_45 :
    ltS20_boxOk 44 ⟨401, 403, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_46 :
    ltS20_boxOk 44 ⟨403, 405, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_47 :
    ltS20_boxOk 44 ⟨405, 407, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_48 :
    ltS20_boxOk 44 ⟨407, 409, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_49 :
    ltS20_boxOk 44 ⟨409, 411, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_50 :
    ltS20_boxOk 44 ⟨411, 413, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_51 :
    ltS20_boxOk 44 ⟨413, 415, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_52 :
    ltS20_boxOk 44 ⟨415, 417, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_53 :
    ltS20_boxOk 44 ⟨417, 419, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_54 :
    ltS20_boxOk 44 ⟨419, 421, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_55 :
    ltS20_boxOk 44 ⟨421, 423, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_56 :
    ltS20_boxOk 44 ⟨423, 425, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_57 :
    ltS20_boxOk 44 ⟨425, 427, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_58 :
    ltS20_boxOk 44 ⟨427, 429, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_59 :
    ltS20_boxOk 44 ⟨429, 431, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_60 :
    ltS20_boxOk 44 ⟨431, 433, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_61 :
    ltS20_boxOk 44 ⟨433, 435, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_62 :
    ltS20_boxOk 44 ⟨435, 437, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_63 :
    ltS20_boxOk 44 ⟨437, 441, 8, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_64 :
    ltS20_boxOk 44 ⟨882, 889, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp44_65 :
    ltS20_boxOk 44 ⟨889, 896, 16, 1, 1, 1⟩ = true := by
  decide +kernel
theorem ltS20_sp44_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      44 56 1 45 1 ltS20_sp44_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp44_65 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
