/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 3 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..12]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp8_0 :
    ltS33_boxOk 8 ⟨18432, 18433, 2048, 32, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_1 :
    ltS33_boxOk 8 ⟨18433, 18435, 2048, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_2 :
    ltS33_boxOk 8 ⟨18435, 18439, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_3 :
    ltS33_boxOk 8 ⟨18439, 18447, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_4 :
    ltS33_boxOk 8 ⟨18447, 18463, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_5 :
    ltS33_boxOk 8 ⟨18463, 18495, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_6 :
    ltS33_boxOk 8 ⟨18495, 18559, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_7 :
    ltS33_boxOk 8 ⟨18559, 18687, 2048, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_8 :
    ltS33_boxOk 8 ⟨18687, 18815, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_9 :
    ltS33_boxOk 8 ⟨18815, 18943, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_10 :
    ltS33_boxOk 8 ⟨18943, 19071, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_11 :
    ltS33_boxOk 8 ⟨19071, 19199, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_12 :
    ltS33_boxOk 8 ⟨19199, 19455, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_13 :
    ltS33_boxOk 8 ⟨19455, 19711, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_14 :
    ltS33_boxOk 8 ⟨19711, 19967, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_15 :
    ltS33_boxOk 8 ⟨19967, 20223, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_16 :
    ltS33_boxOk 8 ⟨20223, 20479, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_17 :
    ltS33_boxOk 8 ⟨20479, 20735, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_18 :
    ltS33_boxOk 8 ⟨20735, 20991, 2048, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_19 :
    ltS33_boxOk 8 ⟨20991, 21247, 2048, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_20 :
    ltS33_boxOk 8 ⟨21247, 21503, 2048, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_21 :
    ltS33_boxOk 8 ⟨21503, 21759, 2048, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_22 :
    ltS33_boxOk 8 ⟨21759, 22015, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_23 :
    ltS33_boxOk 8 ⟨22015, 22271, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_24 :
    ltS33_boxOk 8 ⟨22271, 22527, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_25 :
    ltS33_boxOk 8 ⟨22527, 22783, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_26 :
    ltS33_boxOk 8 ⟨22783, 23039, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_27 :
    ltS33_boxOk 8 ⟨23039, 23551, 2048, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_28 :
    ltS33_boxOk 8 ⟨23551, 24063, 2048, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_29 :
    ltS33_boxOk 8 ⟨24063, 24575, 2048, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_30 :
    ltS33_boxOk 8 ⟨24575, 25087, 2048, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_31 :
    ltS33_boxOk 8 ⟨25087, 25599, 2048, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_32 :
    ltS33_boxOk 8 ⟨25599, 26111, 2048, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_33 :
    ltS33_boxOk 8 ⟨26111, 26623, 2048, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_34 :
    ltS33_boxOk 8 ⟨26623, 27135, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_35 :
    ltS33_boxOk 8 ⟨27135, 27647, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_36 :
    ltS33_boxOk 8 ⟨27647, 28159, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_37 :
    ltS33_boxOk 8 ⟨28159, 28671, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_38 :
    ltS33_boxOk 8 ⟨28671, 29183, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_39 :
    ltS33_boxOk 8 ⟨29183, 29695, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_40 :
    ltS33_boxOk 8 ⟨29695, 30207, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_41 :
    ltS33_boxOk 8 ⟨30207, 30719, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_42 :
    ltS33_boxOk 8 ⟨30719, 31231, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_43 :
    ltS33_boxOk 8 ⟨31231, 32255, 2048, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_44 :
    ltS33_boxOk 8 ⟨32255, 33279, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_45 :
    ltS33_boxOk 8 ⟨33279, 34303, 2048, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_46 :
    ltS33_boxOk 8 ⟨34303, 35327, 2048, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_47 :
    ltS33_boxOk 8 ⟨35327, 36351, 2048, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_48 :
    ltS33_boxOk 8 ⟨36351, 37375, 2048, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_49 :
    ltS33_boxOk 8 ⟨37375, 38399, 2048, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_50 :
    ltS33_boxOk 8 ⟨38399, 39423, 2048, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_51 :
    ltS33_boxOk 8 ⟨39423, 40447, 2048, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_52 :
    ltS33_boxOk 8 ⟨40447, 41471, 2048, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_53 :
    ltS33_boxOk 8 ⟨41471, 42495, 2048, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_54 :
    ltS33_boxOk 8 ⟨42495, 44543, 2048, 26, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_55 :
    ltS33_boxOk 8 ⟨44543, 46591, 2048, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_56 :
    ltS33_boxOk 8 ⟨46591, 48639, 2048, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_57 :
    ltS33_boxOk 8 ⟨48639, 50687, 2048, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_58 :
    ltS33_boxOk 8 ⟨50687, 52735, 2048, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_59 :
    ltS33_boxOk 8 ⟨52735, 54783, 2048, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_60 :
    ltS33_boxOk 8 ⟨54783, 56831, 2048, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_61 :
    ltS33_boxOk 8 ⟨56831, 58879, 2048, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_62 :
    ltS33_boxOk 8 ⟨58879, 60927, 2048, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_63 :
    ltS33_boxOk 8 ⟨60927, 62975, 2048, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_64 :
    ltS33_boxOk 8 ⟨62975, 65023, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_65 :
    ltS33_boxOk 8 ⟨65023, 67071, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_66 :
    ltS33_boxOk 8 ⟨67071, 71167, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_67 :
    ltS33_boxOk 8 ⟨71167, 75263, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_68 :
    ltS33_boxOk 8 ⟨75263, 79359, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_69 :
    ltS33_boxOk 8 ⟨79359, 83455, 2048, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_70 :
    ltS33_boxOk 8 ⟨83455, 87551, 2048, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_71 :
    ltS33_boxOk 8 ⟨87551, 91647, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_72 :
    ltS33_boxOk 8 ⟨91647, 95743, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_73 :
    ltS33_boxOk 8 ⟨95743, 99839, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_74 :
    ltS33_boxOk 8 ⟨99839, 103935, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_75 :
    ltS33_boxOk 8 ⟨103935, 108031, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_76 :
    ltS33_boxOk 8 ⟨108031, 112127, 2048, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_77 :
    ltS33_boxOk 8 ⟨112127, 116223, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_78 :
    ltS33_boxOk 8 ⟨116223, 124415, 2048, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_79 :
    ltS33_boxOk 8 ⟨124415, 132607, 2048, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_80 :
    ltS33_boxOk 8 ⟨265214, 280063, 4096, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_81 :
    ltS33_boxOk 8 ⟨280063, 294912, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      8 72 1
      54783 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      8 72 1
      9 1 (ltS33_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_59 <|
  hr
private theorem ltS33_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      8 72 1
      54783 2048 ltS33_sp8_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp8_81 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS33_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      8 72 1
      9 1 ltS33_sp8_boxes = true :=
  ltS33_sp8_ok_s0 <|
  ltS33_sp8_ok_last

private theorem ltS33_sp10_0 :
    ltS33_boxOk 10 ⟨704, 705, 64, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_1 :
    ltS33_boxOk 10 ⟨705, 707, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_2 :
    ltS33_boxOk 10 ⟨707, 711, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_3 :
    ltS33_boxOk 10 ⟨711, 715, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_4 :
    ltS33_boxOk 10 ⟨715, 723, 64, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_5 :
    ltS33_boxOk 10 ⟨723, 731, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_6 :
    ltS33_boxOk 10 ⟨731, 739, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_7 :
    ltS33_boxOk 10 ⟨739, 747, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_8 :
    ltS33_boxOk 10 ⟨747, 755, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_9 :
    ltS33_boxOk 10 ⟨755, 763, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_10 :
    ltS33_boxOk 10 ⟨763, 771, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_11 :
    ltS33_boxOk 10 ⟨771, 779, 64, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_12 :
    ltS33_boxOk 10 ⟨779, 787, 64, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_13 :
    ltS33_boxOk 10 ⟨787, 803, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_14 :
    ltS33_boxOk 10 ⟨803, 819, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_15 :
    ltS33_boxOk 10 ⟨819, 835, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_16 :
    ltS33_boxOk 10 ⟨835, 851, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_17 :
    ltS33_boxOk 10 ⟨851, 867, 64, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_18 :
    ltS33_boxOk 10 ⟨867, 883, 64, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_19 :
    ltS33_boxOk 10 ⟨883, 899, 64, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_20 :
    ltS33_boxOk 10 ⟨899, 915, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_21 :
    ltS33_boxOk 10 ⟨915, 931, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_22 :
    ltS33_boxOk 10 ⟨931, 947, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_23 :
    ltS33_boxOk 10 ⟨947, 963, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_24 :
    ltS33_boxOk 10 ⟨963, 979, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_25 :
    ltS33_boxOk 10 ⟨979, 995, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_26 :
    ltS33_boxOk 10 ⟨995, 1011, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_27 :
    ltS33_boxOk 10 ⟨1011, 1027, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_28 :
    ltS33_boxOk 10 ⟨1027, 1043, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_29 :
    ltS33_boxOk 10 ⟨1043, 1059, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_30 :
    ltS33_boxOk 10 ⟨1059, 1075, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_31 :
    ltS33_boxOk 10 ⟨1075, 1091, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_32 :
    ltS33_boxOk 10 ⟨1091, 1123, 64, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_33 :
    ltS33_boxOk 10 ⟨1123, 1155, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_34 :
    ltS33_boxOk 10 ⟨1155, 1187, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_35 :
    ltS33_boxOk 10 ⟨1187, 1219, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_36 :
    ltS33_boxOk 10 ⟨1219, 1251, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_37 :
    ltS33_boxOk 10 ⟨1251, 1283, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_38 :
    ltS33_boxOk 10 ⟨1283, 1315, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_39 :
    ltS33_boxOk 10 ⟨1315, 1347, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_40 :
    ltS33_boxOk 10 ⟨1347, 1379, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_41 :
    ltS33_boxOk 10 ⟨1379, 1411, 64, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_42 :
    ltS33_boxOk 10 ⟨1411, 1443, 64, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_43 :
    ltS33_boxOk 10 ⟨1443, 1507, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_44 :
    ltS33_boxOk 10 ⟨1507, 1571, 64, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_45 :
    ltS33_boxOk 10 ⟨1571, 1635, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_46 :
    ltS33_boxOk 10 ⟨1635, 1699, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_47 :
    ltS33_boxOk 10 ⟨1699, 1763, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_48 :
    ltS33_boxOk 10 ⟨1763, 1827, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_49 :
    ltS33_boxOk 10 ⟨1827, 1891, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_50 :
    ltS33_boxOk 10 ⟨1891, 1955, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_51 :
    ltS33_boxOk 10 ⟨1955, 2019, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_52 :
    ltS33_boxOk 10 ⟨2019, 2083, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_53 :
    ltS33_boxOk 10 ⟨2083, 2147, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_54 :
    ltS33_boxOk 10 ⟨2147, 2211, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_55 :
    ltS33_boxOk 10 ⟨2211, 2339, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_56 :
    ltS33_boxOk 10 ⟨2339, 2467, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_57 :
    ltS33_boxOk 10 ⟨2467, 2595, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_58 :
    ltS33_boxOk 10 ⟨2595, 2723, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_59 :
    ltS33_boxOk 10 ⟨2723, 2851, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_60 :
    ltS33_boxOk 10 ⟨2851, 2979, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_61 :
    ltS33_boxOk 10 ⟨2979, 3107, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_62 :
    ltS33_boxOk 10 ⟨3107, 3235, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_63 :
    ltS33_boxOk 10 ⟨3235, 3363, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_64 :
    ltS33_boxOk 10 ⟨3363, 3491, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_65 :
    ltS33_boxOk 10 ⟨3491, 3619, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_66 :
    ltS33_boxOk 10 ⟨3619, 3747, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_67 :
    ltS33_boxOk 10 ⟨3747, 4003, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_68 :
    ltS33_boxOk 10 ⟨4003, 4259, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_69 :
    ltS33_boxOk 10 ⟨8518, 8867, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp10_70 :
    ltS33_boxOk 10 ⟨8867, 9216, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      10 72 1 11 1 ltS33_sp10_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp10_70 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS33_sp12_0 :
    ltS33_boxOk 12 ⟨416, 417, 32, 30, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_1 :
    ltS33_boxOk 12 ⟨417, 419, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_2 :
    ltS33_boxOk 12 ⟨419, 421, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_3 :
    ltS33_boxOk 12 ⟨421, 425, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_4 :
    ltS33_boxOk 12 ⟨425, 429, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_5 :
    ltS33_boxOk 12 ⟨429, 433, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_6 :
    ltS33_boxOk 12 ⟨433, 437, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_7 :
    ltS33_boxOk 12 ⟨437, 441, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_8 :
    ltS33_boxOk 12 ⟨441, 445, 32, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_9 :
    ltS33_boxOk 12 ⟨445, 453, 32, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_10 :
    ltS33_boxOk 12 ⟨453, 461, 32, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_11 :
    ltS33_boxOk 12 ⟨461, 469, 32, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_12 :
    ltS33_boxOk 12 ⟨469, 477, 32, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_13 :
    ltS33_boxOk 12 ⟨477, 485, 32, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_14 :
    ltS33_boxOk 12 ⟨485, 493, 32, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_15 :
    ltS33_boxOk 12 ⟨493, 501, 32, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_16 :
    ltS33_boxOk 12 ⟨501, 509, 32, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_17 :
    ltS33_boxOk 12 ⟨509, 517, 32, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_18 :
    ltS33_boxOk 12 ⟨517, 525, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_19 :
    ltS33_boxOk 12 ⟨525, 533, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_20 :
    ltS33_boxOk 12 ⟨533, 541, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_21 :
    ltS33_boxOk 12 ⟨541, 549, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_22 :
    ltS33_boxOk 12 ⟨549, 557, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_23 :
    ltS33_boxOk 12 ⟨557, 565, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_24 :
    ltS33_boxOk 12 ⟨565, 573, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_25 :
    ltS33_boxOk 12 ⟨573, 581, 32, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_26 :
    ltS33_boxOk 12 ⟨581, 589, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_27 :
    ltS33_boxOk 12 ⟨589, 597, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_28 :
    ltS33_boxOk 12 ⟨597, 605, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_29 :
    ltS33_boxOk 12 ⟨605, 621, 32, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_30 :
    ltS33_boxOk 12 ⟨621, 637, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_31 :
    ltS33_boxOk 12 ⟨637, 653, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_32 :
    ltS33_boxOk 12 ⟨653, 669, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_33 :
    ltS33_boxOk 12 ⟨669, 685, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_34 :
    ltS33_boxOk 12 ⟨685, 701, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_35 :
    ltS33_boxOk 12 ⟨701, 717, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_36 :
    ltS33_boxOk 12 ⟨717, 733, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_37 :
    ltS33_boxOk 12 ⟨733, 749, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_38 :
    ltS33_boxOk 12 ⟨749, 765, 32, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_39 :
    ltS33_boxOk 12 ⟨765, 781, 32, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_40 :
    ltS33_boxOk 12 ⟨781, 797, 32, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_41 :
    ltS33_boxOk 12 ⟨797, 829, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_42 :
    ltS33_boxOk 12 ⟨829, 861, 32, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_43 :
    ltS33_boxOk 12 ⟨861, 893, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_44 :
    ltS33_boxOk 12 ⟨893, 925, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_45 :
    ltS33_boxOk 12 ⟨925, 957, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_46 :
    ltS33_boxOk 12 ⟨957, 989, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_47 :
    ltS33_boxOk 12 ⟨989, 1021, 32, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_48 :
    ltS33_boxOk 12 ⟨1021, 1053, 32, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_49 :
    ltS33_boxOk 12 ⟨1053, 1085, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_50 :
    ltS33_boxOk 12 ⟨1085, 1117, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_51 :
    ltS33_boxOk 12 ⟨1117, 1149, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_52 :
    ltS33_boxOk 12 ⟨1149, 1213, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_53 :
    ltS33_boxOk 12 ⟨1213, 1277, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_54 :
    ltS33_boxOk 12 ⟨1277, 1341, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_55 :
    ltS33_boxOk 12 ⟨1341, 1405, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_56 :
    ltS33_boxOk 12 ⟨1405, 1469, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_57 :
    ltS33_boxOk 12 ⟨1469, 1533, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_58 :
    ltS33_boxOk 12 ⟨1533, 1597, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_59 :
    ltS33_boxOk 12 ⟨1597, 1661, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_60 :
    ltS33_boxOk 12 ⟨1661, 1725, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_61 :
    ltS33_boxOk 12 ⟨1725, 1789, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_62 :
    ltS33_boxOk 12 ⟨1789, 1853, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_63 :
    ltS33_boxOk 12 ⟨1853, 1917, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_64 :
    ltS33_boxOk 12 ⟨1917, 2045, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_65 :
    ltS33_boxOk 12 ⟨2045, 2173, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp12_66 :
    ltS33_boxOk 12 ⟨2173, 2304, 32, 3, 3, 0⟩ = true := by
  decide +kernel
theorem ltS33_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      12 72 1 13 1 ltS33_sp12_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp12_66 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
