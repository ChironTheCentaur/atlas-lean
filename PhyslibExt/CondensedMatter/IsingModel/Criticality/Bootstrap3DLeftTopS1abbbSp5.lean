/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbbCore

/-!
# Single Spin Chunk 5 for `[0.5013125, 0.5015] (Δ_ε ≥ 1.0900)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS1abbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abbb_sp12_0 :
    ltS1abbb_boxOk 12 ⟨6656, 6657, 512, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_1 :
    ltS1abbb_boxOk 12 ⟨6657, 6659, 512, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_2 :
    ltS1abbb_boxOk 12 ⟨6659, 6663, 512, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_3 :
    ltS1abbb_boxOk 12 ⟨6663, 6667, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_4 :
    ltS1abbb_boxOk 12 ⟨6667, 6671, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_5 :
    ltS1abbb_boxOk 12 ⟨6671, 6679, 512, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_6 :
    ltS1abbb_boxOk 12 ⟨6679, 6687, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_7 :
    ltS1abbb_boxOk 12 ⟨6687, 6695, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_8 :
    ltS1abbb_boxOk 12 ⟨6695, 6703, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_9 :
    ltS1abbb_boxOk 12 ⟨6703, 6711, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_10 :
    ltS1abbb_boxOk 12 ⟨6711, 6719, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_11 :
    ltS1abbb_boxOk 12 ⟨6719, 6727, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_12 :
    ltS1abbb_boxOk 12 ⟨6727, 6743, 512, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_13 :
    ltS1abbb_boxOk 12 ⟨6743, 6759, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_14 :
    ltS1abbb_boxOk 12 ⟨6759, 6775, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_15 :
    ltS1abbb_boxOk 12 ⟨6775, 6791, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_16 :
    ltS1abbb_boxOk 12 ⟨6791, 6807, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_17 :
    ltS1abbb_boxOk 12 ⟨6807, 6823, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_18 :
    ltS1abbb_boxOk 12 ⟨6823, 6839, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_19 :
    ltS1abbb_boxOk 12 ⟨6839, 6855, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_20 :
    ltS1abbb_boxOk 12 ⟨6855, 6871, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_21 :
    ltS1abbb_boxOk 12 ⟨6871, 6887, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_22 :
    ltS1abbb_boxOk 12 ⟨6887, 6903, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_23 :
    ltS1abbb_boxOk 12 ⟨6903, 6919, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_24 :
    ltS1abbb_boxOk 12 ⟨6919, 6935, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_25 :
    ltS1abbb_boxOk 12 ⟨6935, 6967, 512, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_26 :
    ltS1abbb_boxOk 12 ⟨6967, 6999, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_27 :
    ltS1abbb_boxOk 12 ⟨6999, 7031, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_28 :
    ltS1abbb_boxOk 12 ⟨7031, 7063, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_29 :
    ltS1abbb_boxOk 12 ⟨7063, 7095, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_30 :
    ltS1abbb_boxOk 12 ⟨7095, 7127, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_31 :
    ltS1abbb_boxOk 12 ⟨7127, 7159, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_32 :
    ltS1abbb_boxOk 12 ⟨7159, 7191, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_33 :
    ltS1abbb_boxOk 12 ⟨7191, 7223, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_34 :
    ltS1abbb_boxOk 12 ⟨7223, 7255, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_35 :
    ltS1abbb_boxOk 12 ⟨7255, 7287, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_36 :
    ltS1abbb_boxOk 12 ⟨7287, 7319, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_37 :
    ltS1abbb_boxOk 12 ⟨7319, 7351, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_38 :
    ltS1abbb_boxOk 12 ⟨7351, 7383, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_39 :
    ltS1abbb_boxOk 12 ⟨7383, 7415, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_40 :
    ltS1abbb_boxOk 12 ⟨7415, 7447, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_41 :
    ltS1abbb_boxOk 12 ⟨7447, 7479, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_42 :
    ltS1abbb_boxOk 12 ⟨7479, 7511, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_43 :
    ltS1abbb_boxOk 12 ⟨7511, 7543, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_44 :
    ltS1abbb_boxOk 12 ⟨7543, 7575, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_45 :
    ltS1abbb_boxOk 12 ⟨7575, 7607, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_46 :
    ltS1abbb_boxOk 12 ⟨7607, 7639, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_47 :
    ltS1abbb_boxOk 12 ⟨7639, 7671, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_48 :
    ltS1abbb_boxOk 12 ⟨7671, 7703, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_49 :
    ltS1abbb_boxOk 12 ⟨7703, 7735, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_50 :
    ltS1abbb_boxOk 12 ⟨7735, 7767, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_51 :
    ltS1abbb_boxOk 12 ⟨7767, 7831, 512, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_52 :
    ltS1abbb_boxOk 12 ⟨7831, 7895, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_53 :
    ltS1abbb_boxOk 12 ⟨7895, 7959, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_54 :
    ltS1abbb_boxOk 12 ⟨7959, 8023, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_55 :
    ltS1abbb_boxOk 12 ⟨8023, 8087, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_56 :
    ltS1abbb_boxOk 12 ⟨8087, 8151, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_57 :
    ltS1abbb_boxOk 12 ⟨8151, 8215, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_58 :
    ltS1abbb_boxOk 12 ⟨8215, 8279, 512, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_59 :
    ltS1abbb_boxOk 12 ⟨8279, 8343, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_60 :
    ltS1abbb_boxOk 12 ⟨8343, 8407, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_61 :
    ltS1abbb_boxOk 12 ⟨8407, 8471, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_62 :
    ltS1abbb_boxOk 12 ⟨8471, 8535, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_63 :
    ltS1abbb_boxOk 12 ⟨8535, 8599, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_64 :
    ltS1abbb_boxOk 12 ⟨8599, 8663, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_65 :
    ltS1abbb_boxOk 12 ⟨8663, 8727, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_66 :
    ltS1abbb_boxOk 12 ⟨8727, 8791, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_67 :
    ltS1abbb_boxOk 12 ⟨8791, 8919, 512, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_68 :
    ltS1abbb_boxOk 12 ⟨8919, 9047, 512, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_69 :
    ltS1abbb_boxOk 12 ⟨9047, 9175, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_70 :
    ltS1abbb_boxOk 12 ⟨9175, 9303, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_71 :
    ltS1abbb_boxOk 12 ⟨9303, 9431, 512, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_72 :
    ltS1abbb_boxOk 12 ⟨9431, 9559, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_73 :
    ltS1abbb_boxOk 12 ⟨9559, 9687, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_74 :
    ltS1abbb_boxOk 12 ⟨9687, 9815, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_75 :
    ltS1abbb_boxOk 12 ⟨9815, 9943, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_76 :
    ltS1abbb_boxOk 12 ⟨9943, 10071, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_77 :
    ltS1abbb_boxOk 12 ⟨10071, 10199, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_78 :
    ltS1abbb_boxOk 12 ⟨10199, 10455, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_79 :
    ltS1abbb_boxOk 12 ⟨10455, 10711, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_80 :
    ltS1abbb_boxOk 12 ⟨10711, 10967, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_81 :
    ltS1abbb_boxOk 12 ⟨10967, 11223, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_82 :
    ltS1abbb_boxOk 12 ⟨11223, 11479, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_83 :
    ltS1abbb_boxOk 12 ⟨11479, 11735, 512, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_84 :
    ltS1abbb_boxOk 12 ⟨11735, 11991, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_85 :
    ltS1abbb_boxOk 12 ⟨11991, 12247, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_86 :
    ltS1abbb_boxOk 12 ⟨12247, 12503, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_87 :
    ltS1abbb_boxOk 12 ⟨12503, 12759, 512, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_88 :
    ltS1abbb_boxOk 12 ⟨12759, 13271, 512, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_89 :
    ltS1abbb_boxOk 12 ⟨13271, 13783, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_90 :
    ltS1abbb_boxOk 12 ⟨13783, 14295, 512, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_91 :
    ltS1abbb_boxOk 12 ⟨14295, 14807, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_92 :
    ltS1abbb_boxOk 12 ⟨14807, 15319, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_93 :
    ltS1abbb_boxOk 12 ⟨15319, 15831, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_94 :
    ltS1abbb_boxOk 12 ⟨15831, 16343, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_95 :
    ltS1abbb_boxOk 12 ⟨16343, 16855, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_96 :
    ltS1abbb_boxOk 12 ⟨16855, 17367, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_97 :
    ltS1abbb_boxOk 12 ⟨17367, 18391, 512, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_98 :
    ltS1abbb_boxOk 12 ⟨18391, 19415, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_99 :
    ltS1abbb_boxOk 12 ⟨19415, 20480, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      12 40 1
      8343 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      12 40 1
      13 1 (ltS1abbb_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_59 <|
  hr
private theorem ltS1abbb_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      12 40 1
      8343 512 ltS1abbb_sp12_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp12_99 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abbb_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      12 40 1
      13 1 ltS1abbb_sp12_boxes = true :=
  ltS1abbb_sp12_ok_s0 <|
  ltS1abbb_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
