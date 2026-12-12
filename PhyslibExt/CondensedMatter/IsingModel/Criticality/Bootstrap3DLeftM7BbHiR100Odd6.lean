/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR100Core

/-!
# Mixed Odd Chunk 6 for `[0.5135,0.51425]x[1.365,1.3665]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hr1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_00_od6_0 :
    m7hr1_00_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_1 :
    m7hr1_00_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_2 :
    m7hr1_00_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_3 :
    m7hr1_00_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_4 :
    m7hr1_00_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_5 :
    m7hr1_00_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_6 :
    m7hr1_00_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_7 :
    m7hr1_00_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_8 :
    m7hr1_00_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_9 :
    m7hr1_00_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_10 :
    m7hr1_00_odBoxOk 6
      ⟨244, 245, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_11 :
    m7hr1_00_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_12 :
    m7hr1_00_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_13 :
    m7hr1_00_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_14 :
    m7hr1_00_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_15 :
    m7hr1_00_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_16 :
    m7hr1_00_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_17 :
    m7hr1_00_odBoxOk 6
      ⟨248, 249, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_18 :
    m7hr1_00_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_19 :
    m7hr1_00_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_20 :
    m7hr1_00_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_21 :
    m7hr1_00_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_22 :
    m7hr1_00_odBoxOk 6
      ⟨253, 255, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_23 :
    m7hr1_00_odBoxOk 6
      ⟨255, 257, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_24 :
    m7hr1_00_odBoxOk 6
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_25 :
    m7hr1_00_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_26 :
    m7hr1_00_odBoxOk 6
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_27 :
    m7hr1_00_odBoxOk 6
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_28 :
    m7hr1_00_odBoxOk 6
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_29 :
    m7hr1_00_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_30 :
    m7hr1_00_odBoxOk 6
      ⟨269, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_31 :
    m7hr1_00_odBoxOk 6
      ⟨273, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_32 :
    m7hr1_00_odBoxOk 6
      ⟨277, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_33 :
    m7hr1_00_odBoxOk 6
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_34 :
    m7hr1_00_odBoxOk 6
      ⟨285, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_35 :
    m7hr1_00_odBoxOk 6
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_36 :
    m7hr1_00_odBoxOk 6
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_37 :
    m7hr1_00_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_38 :
    m7hr1_00_odBoxOk 6
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_39 :
    m7hr1_00_odBoxOk 6
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_40 :
    m7hr1_00_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_41 :
    m7hr1_00_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_42 :
    m7hr1_00_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_43 :
    m7hr1_00_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_44 :
    m7hr1_00_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_45 :
    m7hr1_00_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_46 :
    m7hr1_00_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_47 :
    m7hr1_00_odBoxOk 6
      ⟨337, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_48 :
    m7hr1_00_odBoxOk 6
      ⟨341, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_49 :
    m7hr1_00_odBoxOk 6
      ⟨345, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_50 :
    m7hr1_00_odBoxOk 6
      ⟨349, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_51 :
    m7hr1_00_odBoxOk 6
      ⟨353, 357, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_52 :
    m7hr1_00_odBoxOk 6
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_53 :
    m7hr1_00_odBoxOk 6
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_54 :
    m7hr1_00_odBoxOk 6
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_55 :
    m7hr1_00_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_56 :
    m7hr1_00_odBoxOk 6
      ⟨365, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_57 :
    m7hr1_00_odBoxOk 6
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_58 :
    m7hr1_00_odBoxOk 6
      ⟨369, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_59 :
    m7hr1_00_odBoxOk 6
      ⟨371, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_60 :
    m7hr1_00_odBoxOk 6
      ⟨373, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_61 :
    m7hr1_00_odBoxOk 6
      ⟨375, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_62 :
    m7hr1_00_odBoxOk 6
      ⟨377, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_63 :
    m7hr1_00_odBoxOk 6
      ⟨379, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_64 :
    m7hr1_00_odBoxOk 6
      ⟨381, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_65 :
    m7hr1_00_odBoxOk 6
      ⟨383, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_66 :
    m7hr1_00_odBoxOk 6
      ⟨385, 387, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_67 :
    m7hr1_00_odBoxOk 6
      ⟨387, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_68 :
    m7hr1_00_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_69 :
    m7hr1_00_odBoxOk 6
      ⟨391, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_70 :
    m7hr1_00_odBoxOk 6
      ⟨393, 397, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_71 :
    m7hr1_00_odBoxOk 6
      ⟨397, 401, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_72 :
    m7hr1_00_odBoxOk 6
      ⟨401, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_73 :
    m7hr1_00_odBoxOk 6
      ⟨405, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_74 :
    m7hr1_00_odBoxOk 6
      ⟨409, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_75 :
    m7hr1_00_odBoxOk 6
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_76 :
    m7hr1_00_odBoxOk 6
      ⟨417, 421, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_77 :
    m7hr1_00_odBoxOk 6
      ⟨421, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_78 :
    m7hr1_00_odBoxOk 6
      ⟨425, 433, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_79 :
    m7hr1_00_odBoxOk 6
      ⟨433, 441, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_80 :
    m7hr1_00_odBoxOk 6
      ⟨441, 449, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_81 :
    m7hr1_00_odBoxOk 6
      ⟨449, 457, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_82 :
    m7hr1_00_odBoxOk 6
      ⟨457, 465, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_83 :
    m7hr1_00_odBoxOk 6
      ⟨465, 473, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_84 :
    m7hr1_00_odBoxOk 6
      ⟨473, 481, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_85 :
    m7hr1_00_odBoxOk 6
      ⟨481, 489, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_86 :
    m7hr1_00_odBoxOk 6
      ⟨489, 497, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_87 :
    m7hr1_00_odBoxOk 6
      ⟨497, 513, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_88 :
    m7hr1_00_odBoxOk 6
      ⟨513, 529, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_89 :
    m7hr1_00_odBoxOk 6
      ⟨529, 545, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_90 :
    m7hr1_00_odBoxOk 6
      ⟨545, 561, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_91 :
    m7hr1_00_odBoxOk 6
      ⟨561, 577, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_92 :
    m7hr1_00_odBoxOk 6
      ⟨577, 593, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_93 :
    m7hr1_00_odBoxOk 6
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_94 :
    m7hr1_00_odBoxOk 6
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_95 :
    m7hr1_00_odBoxOk 6
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_96 :
    m7hr1_00_odBoxOk 6
      ⟨641, 673, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_97 :
    m7hr1_00_odBoxOk 6
      ⟨673, 705, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_98 :
    m7hr1_00_odBoxOk 6
      ⟨705, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_99 :
    m7hr1_00_odBoxOk 6
      ⟨737, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_100 :
    m7hr1_00_odBoxOk 6
      ⟨769, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_101 :
    m7hr1_00_odBoxOk 6
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_102 :
    m7hr1_00_odBoxOk 6
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_103 :
    m7hr1_00_odBoxOk 6
      ⟨865, 897, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_104 :
    m7hr1_00_odBoxOk 6
      ⟨897, 929, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_105 :
    m7hr1_00_odBoxOk 6
      ⟨929, 993, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_106 :
    m7hr1_00_odBoxOk 6
      ⟨993, 1057, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_107 :
    m7hr1_00_odBoxOk 6
      ⟨1057, 1121, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_108 :
    m7hr1_00_odBoxOk 6
      ⟨1121, 1185, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_109 :
    m7hr1_00_odBoxOk 6
      ⟨1185, 1249, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_110 :
    m7hr1_00_odBoxOk 6
      ⟨1249, 1313, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_111 :
    m7hr1_00_odBoxOk 6
      ⟨1313, 1377, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_112 :
    m7hr1_00_odBoxOk 6
      ⟨1377, 1441, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_113 :
    m7hr1_00_odBoxOk 6
      ⟨1441, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_00_pPos m7hr1_00_pNeg m7hr1_00_pPosCol m7hr1_00_pNegCol
      2054 2057 5460 5466 4000 6
      48 1
      373 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_00_pPos m7hr1_00_pNeg m7hr1_00_pPosCol m7hr1_00_pNegCol
      2054 2057 5460 5466 4000 6
      48 1
      7 1 (m7hr1_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_59 <|
  hr
private theorem m7hr1_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_00_pPos m7hr1_00_pNeg m7hr1_00_pPosCol m7hr1_00_pNegCol
      2054 2057 5460 5466 4000 6
      48 1
      373 32 m7hr1_00_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_00_od6_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_00_pPos m7hr1_00_pNeg m7hr1_00_pPosCol m7hr1_00_pNegCol
      2054 2057 5460 5466 4000 6
      48 1
      7 1 m7hr1_00_od6_boxes = true :=
  m7hr1_00_od6_ok_s0 <|
  m7hr1_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
