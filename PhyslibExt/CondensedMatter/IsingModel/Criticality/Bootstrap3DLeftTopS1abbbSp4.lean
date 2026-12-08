/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbbCore

/-!
# Single Spin Chunk 4 for `[0.5013125, 0.5015] (Δ_ε ≥ 1.0900)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS1abbb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abbb_sp10_0 :
    ltS1abbb_boxOk 10 ⟨5632, 5633, 512, 15, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_1 :
    ltS1abbb_boxOk 10 ⟨5633, 5635, 512, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_2 :
    ltS1abbb_boxOk 10 ⟨5635, 5639, 512, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_3 :
    ltS1abbb_boxOk 10 ⟨5639, 5643, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_4 :
    ltS1abbb_boxOk 10 ⟨5643, 5651, 512, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_5 :
    ltS1abbb_boxOk 10 ⟨5651, 5659, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_6 :
    ltS1abbb_boxOk 10 ⟨5659, 5667, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_7 :
    ltS1abbb_boxOk 10 ⟨5667, 5675, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_8 :
    ltS1abbb_boxOk 10 ⟨5675, 5683, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_9 :
    ltS1abbb_boxOk 10 ⟨5683, 5691, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_10 :
    ltS1abbb_boxOk 10 ⟨5691, 5699, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_11 :
    ltS1abbb_boxOk 10 ⟨5699, 5715, 512, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_12 :
    ltS1abbb_boxOk 10 ⟨5715, 5731, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_13 :
    ltS1abbb_boxOk 10 ⟨5731, 5747, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_14 :
    ltS1abbb_boxOk 10 ⟨5747, 5763, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_15 :
    ltS1abbb_boxOk 10 ⟨5763, 5779, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_16 :
    ltS1abbb_boxOk 10 ⟨5779, 5795, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_17 :
    ltS1abbb_boxOk 10 ⟨5795, 5811, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_18 :
    ltS1abbb_boxOk 10 ⟨5811, 5827, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_19 :
    ltS1abbb_boxOk 10 ⟨5827, 5843, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_20 :
    ltS1abbb_boxOk 10 ⟨5843, 5859, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_21 :
    ltS1abbb_boxOk 10 ⟨5859, 5875, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_22 :
    ltS1abbb_boxOk 10 ⟨5875, 5891, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_23 :
    ltS1abbb_boxOk 10 ⟨5891, 5907, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_24 :
    ltS1abbb_boxOk 10 ⟨5907, 5923, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_25 :
    ltS1abbb_boxOk 10 ⟨5923, 5939, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_26 :
    ltS1abbb_boxOk 10 ⟨5939, 5971, 512, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_27 :
    ltS1abbb_boxOk 10 ⟨5971, 6003, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_28 :
    ltS1abbb_boxOk 10 ⟨6003, 6035, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_29 :
    ltS1abbb_boxOk 10 ⟨6035, 6067, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_30 :
    ltS1abbb_boxOk 10 ⟨6067, 6099, 512, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_31 :
    ltS1abbb_boxOk 10 ⟨6099, 6131, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_32 :
    ltS1abbb_boxOk 10 ⟨6131, 6163, 512, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_33 :
    ltS1abbb_boxOk 10 ⟨6163, 6195, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_34 :
    ltS1abbb_boxOk 10 ⟨6195, 6227, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_35 :
    ltS1abbb_boxOk 10 ⟨6227, 6259, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_36 :
    ltS1abbb_boxOk 10 ⟨6259, 6291, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_37 :
    ltS1abbb_boxOk 10 ⟨6291, 6323, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_38 :
    ltS1abbb_boxOk 10 ⟨6323, 6355, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_39 :
    ltS1abbb_boxOk 10 ⟨6355, 6387, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_40 :
    ltS1abbb_boxOk 10 ⟨6387, 6419, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_41 :
    ltS1abbb_boxOk 10 ⟨6419, 6451, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_42 :
    ltS1abbb_boxOk 10 ⟨6451, 6483, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_43 :
    ltS1abbb_boxOk 10 ⟨6483, 6515, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_44 :
    ltS1abbb_boxOk 10 ⟨6515, 6547, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_45 :
    ltS1abbb_boxOk 10 ⟨6547, 6579, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_46 :
    ltS1abbb_boxOk 10 ⟨6579, 6611, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_47 :
    ltS1abbb_boxOk 10 ⟨6611, 6643, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_48 :
    ltS1abbb_boxOk 10 ⟨6643, 6675, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_49 :
    ltS1abbb_boxOk 10 ⟨6675, 6707, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_50 :
    ltS1abbb_boxOk 10 ⟨6707, 6739, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_51 :
    ltS1abbb_boxOk 10 ⟨6739, 6771, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_52 :
    ltS1abbb_boxOk 10 ⟨6771, 6803, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_53 :
    ltS1abbb_boxOk 10 ⟨6803, 6835, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_54 :
    ltS1abbb_boxOk 10 ⟨6835, 6867, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_55 :
    ltS1abbb_boxOk 10 ⟨6867, 6899, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_56 :
    ltS1abbb_boxOk 10 ⟨6899, 6931, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_57 :
    ltS1abbb_boxOk 10 ⟨6931, 6963, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_58 :
    ltS1abbb_boxOk 10 ⟨6963, 6995, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_59 :
    ltS1abbb_boxOk 10 ⟨6995, 7027, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_60 :
    ltS1abbb_boxOk 10 ⟨7027, 7059, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_61 :
    ltS1abbb_boxOk 10 ⟨7059, 7091, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_62 :
    ltS1abbb_boxOk 10 ⟨7091, 7123, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_63 :
    ltS1abbb_boxOk 10 ⟨7123, 7155, 512, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_64 :
    ltS1abbb_boxOk 10 ⟨7155, 7219, 512, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_65 :
    ltS1abbb_boxOk 10 ⟨7219, 7283, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_66 :
    ltS1abbb_boxOk 10 ⟨7283, 7347, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_67 :
    ltS1abbb_boxOk 10 ⟨7347, 7411, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_68 :
    ltS1abbb_boxOk 10 ⟨7411, 7475, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_69 :
    ltS1abbb_boxOk 10 ⟨7475, 7539, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_70 :
    ltS1abbb_boxOk 10 ⟨7539, 7603, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_71 :
    ltS1abbb_boxOk 10 ⟨7603, 7667, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_72 :
    ltS1abbb_boxOk 10 ⟨7667, 7731, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_73 :
    ltS1abbb_boxOk 10 ⟨7731, 7795, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_74 :
    ltS1abbb_boxOk 10 ⟨7795, 7859, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_75 :
    ltS1abbb_boxOk 10 ⟨7859, 7923, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_76 :
    ltS1abbb_boxOk 10 ⟨7923, 7987, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_77 :
    ltS1abbb_boxOk 10 ⟨7987, 8051, 512, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_78 :
    ltS1abbb_boxOk 10 ⟨8051, 8179, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_79 :
    ltS1abbb_boxOk 10 ⟨8179, 8307, 512, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_80 :
    ltS1abbb_boxOk 10 ⟨8307, 8435, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_81 :
    ltS1abbb_boxOk 10 ⟨8435, 8563, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_82 :
    ltS1abbb_boxOk 10 ⟨8563, 8691, 512, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_83 :
    ltS1abbb_boxOk 10 ⟨8691, 8819, 512, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_84 :
    ltS1abbb_boxOk 10 ⟨8819, 8947, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_85 :
    ltS1abbb_boxOk 10 ⟨8947, 9075, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_86 :
    ltS1abbb_boxOk 10 ⟨9075, 9203, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_87 :
    ltS1abbb_boxOk 10 ⟨9203, 9331, 512, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_88 :
    ltS1abbb_boxOk 10 ⟨9331, 9459, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_89 :
    ltS1abbb_boxOk 10 ⟨9459, 9715, 512, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_90 :
    ltS1abbb_boxOk 10 ⟨9715, 9971, 512, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_91 :
    ltS1abbb_boxOk 10 ⟨9971, 10227, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_92 :
    ltS1abbb_boxOk 10 ⟨10227, 10483, 512, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_93 :
    ltS1abbb_boxOk 10 ⟨10483, 10739, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_94 :
    ltS1abbb_boxOk 10 ⟨10739, 10995, 512, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_95 :
    ltS1abbb_boxOk 10 ⟨10995, 11251, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_96 :
    ltS1abbb_boxOk 10 ⟨11251, 11507, 512, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_97 :
    ltS1abbb_boxOk 10 ⟨11507, 11763, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_98 :
    ltS1abbb_boxOk 10 ⟨11763, 12019, 512, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_99 :
    ltS1abbb_boxOk 10 ⟨12019, 12531, 512, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_100 :
    ltS1abbb_boxOk 10 ⟨12531, 13043, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_101 :
    ltS1abbb_boxOk 10 ⟨13043, 13555, 512, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_102 :
    ltS1abbb_boxOk 10 ⟨13555, 14067, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_103 :
    ltS1abbb_boxOk 10 ⟨14067, 14579, 512, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_104 :
    ltS1abbb_boxOk 10 ⟨14579, 15091, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_105 :
    ltS1abbb_boxOk 10 ⟨15091, 15603, 512, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_106 :
    ltS1abbb_boxOk 10 ⟨15603, 16115, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_107 :
    ltS1abbb_boxOk 10 ⟨16115, 16627, 512, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_108 :
    ltS1abbb_boxOk 10 ⟨16627, 17139, 512, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_109 :
    ltS1abbb_boxOk 10 ⟨17139, 18163, 512, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_110 :
    ltS1abbb_boxOk 10 ⟨18163, 19187, 512, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_111 :
    ltS1abbb_boxOk 10 ⟨38374, 39667, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_112 :
    ltS1abbb_boxOk 10 ⟨39667, 40960, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abbb_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      10 40 1
      7027 512 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      10 40 1
      11 1 (ltS1abbb_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_59 <|
  hr
private theorem ltS1abbb_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      10 40 1
      7027 512 ltS1abbb_sp10_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abbb_sp10_112 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abbb_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abbb_m11 ltS1abbb_m11Col ltS1abbb_hsI
      10 40 1
      11 1 ltS1abbb_sp10_boxes = true :=
  ltS1abbb_sp10_ok_s0 <|
  ltS1abbb_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
