/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.400125,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t09_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbabb_od3_0 :
    m9t09_04bbabb_odBoxOk 3
      ⟨512, 513, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_1 :
    m9t09_04bbabb_odBoxOk 3
      ⟨513, 515, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_2 :
    m9t09_04bbabb_odBoxOk 3
      ⟨515, 519, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_3 :
    m9t09_04bbabb_odBoxOk 3
      ⟨519, 527, 128, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_4 :
    m9t09_04bbabb_odBoxOk 3
      ⟨527, 535, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_5 :
    m9t09_04bbabb_odBoxOk 3
      ⟨535, 543, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_6 :
    m9t09_04bbabb_odBoxOk 3
      ⟨543, 551, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_7 :
    m9t09_04bbabb_odBoxOk 3
      ⟨551, 559, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_8 :
    m9t09_04bbabb_odBoxOk 3
      ⟨559, 563, 128, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_9 :
    m9t09_04bbabb_odBoxOk 3
      ⟨563, 567, 128, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_10 :
    m9t09_04bbabb_odBoxOk 3
      ⟨567, 571, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_11 :
    m9t09_04bbabb_odBoxOk 3
      ⟨571, 575, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_12 :
    m9t09_04bbabb_odBoxOk 3
      ⟨575, 579, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_13 :
    m9t09_04bbabb_odBoxOk 3
      ⟨579, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_14 :
    m9t09_04bbabb_odBoxOk 3
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_15 :
    m9t09_04bbabb_odBoxOk 3
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_16 :
    m9t09_04bbabb_odBoxOk 3
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_17 :
    m9t09_04bbabb_odBoxOk 3
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_18 :
    m9t09_04bbabb_odBoxOk 3
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_19 :
    m9t09_04bbabb_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_20 :
    m9t09_04bbabb_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_21 :
    m9t09_04bbabb_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_22 :
    m9t09_04bbabb_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_23 :
    m9t09_04bbabb_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_24 :
    m9t09_04bbabb_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_25 :
    m9t09_04bbabb_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_26 :
    m9t09_04bbabb_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_27 :
    m9t09_04bbabb_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_28 :
    m9t09_04bbabb_odBoxOk 3
      ⟨300, 301, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_29 :
    m9t09_04bbabb_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_30 :
    m9t09_04bbabb_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_31 :
    m9t09_04bbabb_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_32 :
    m9t09_04bbabb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_33 :
    m9t09_04bbabb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_34 :
    m9t09_04bbabb_odBoxOk 3
      ⟨153, 154, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_35 :
    m9t09_04bbabb_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_36 :
    m9t09_04bbabb_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_37 :
    m9t09_04bbabb_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_38 :
    m9t09_04bbabb_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_39 :
    m9t09_04bbabb_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_40 :
    m9t09_04bbabb_odBoxOk 3
      ⟨159, 161, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_41 :
    m9t09_04bbabb_odBoxOk 3
      ⟨161, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_42 :
    m9t09_04bbabb_odBoxOk 3
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_43 :
    m9t09_04bbabb_odBoxOk 3
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_44 :
    m9t09_04bbabb_odBoxOk 3
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_45 :
    m9t09_04bbabb_odBoxOk 3
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_46 :
    m9t09_04bbabb_odBoxOk 3
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_47 :
    m9t09_04bbabb_odBoxOk 3
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_48 :
    m9t09_04bbabb_odBoxOk 3
      ⟨175, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_49 :
    m9t09_04bbabb_odBoxOk 3
      ⟨179, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_50 :
    m9t09_04bbabb_odBoxOk 3
      ⟨183, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_51 :
    m9t09_04bbabb_odBoxOk 3
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_52 :
    m9t09_04bbabb_odBoxOk 3
      ⟨191, 195, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_53 :
    m9t09_04bbabb_odBoxOk 3
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_54 :
    m9t09_04bbabb_odBoxOk 3
      ⟨199, 203, 32, 42, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_55 :
    m9t09_04bbabb_odBoxOk 3
      ⟨203, 207, 32, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_56 :
    m9t09_04bbabb_odBoxOk 3
      ⟨207, 211, 32, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_57 :
    m9t09_04bbabb_odBoxOk 3
      ⟨211, 215, 32, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_58 :
    m9t09_04bbabb_odBoxOk 3
      ⟨215, 219, 32, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_59 :
    m9t09_04bbabb_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_60 :
    m9t09_04bbabb_odBoxOk 3
      ⟨223, 227, 32, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_61 :
    m9t09_04bbabb_odBoxOk 3
      ⟨227, 231, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_62 :
    m9t09_04bbabb_odBoxOk 3
      ⟨231, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_63 :
    m9t09_04bbabb_odBoxOk 3
      ⟨239, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_64 :
    m9t09_04bbabb_odBoxOk 3
      ⟨247, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_65 :
    m9t09_04bbabb_odBoxOk 3
      ⟨255, 263, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_66 :
    m9t09_04bbabb_odBoxOk 3
      ⟨263, 271, 32, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_67 :
    m9t09_04bbabb_odBoxOk 3
      ⟨271, 279, 32, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_68 :
    m9t09_04bbabb_odBoxOk 3
      ⟨279, 287, 32, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_69 :
    m9t09_04bbabb_odBoxOk 3
      ⟨287, 295, 32, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_70 :
    m9t09_04bbabb_odBoxOk 3
      ⟨295, 303, 32, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_71 :
    m9t09_04bbabb_odBoxOk 3
      ⟨303, 311, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_72 :
    m9t09_04bbabb_odBoxOk 3
      ⟨311, 319, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_73 :
    m9t09_04bbabb_odBoxOk 3
      ⟨319, 327, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_74 :
    m9t09_04bbabb_odBoxOk 3
      ⟨327, 335, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_75 :
    m9t09_04bbabb_odBoxOk 3
      ⟨335, 343, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_76 :
    m9t09_04bbabb_odBoxOk 3
      ⟨343, 351, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_77 :
    m9t09_04bbabb_odBoxOk 3
      ⟨351, 359, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_78 :
    m9t09_04bbabb_odBoxOk 3
      ⟨359, 367, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_79 :
    m9t09_04bbabb_odBoxOk 3
      ⟨367, 375, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_80 :
    m9t09_04bbabb_odBoxOk 3
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_81 :
    m9t09_04bbabb_odBoxOk 3
      ⟨383, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_82 :
    m9t09_04bbabb_odBoxOk 3
      ⟨391, 399, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_83 :
    m9t09_04bbabb_odBoxOk 3
      ⟨399, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_84 :
    m9t09_04bbabb_odBoxOk 3
      ⟨407, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_85 :
    m9t09_04bbabb_odBoxOk 3
      ⟨415, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_86 :
    m9t09_04bbabb_odBoxOk 3
      ⟨423, 431, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_87 :
    m9t09_04bbabb_odBoxOk 3
      ⟨431, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_88 :
    m9t09_04bbabb_odBoxOk 3
      ⟨439, 447, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_89 :
    m9t09_04bbabb_odBoxOk 3
      ⟨447, 455, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_90 :
    m9t09_04bbabb_odBoxOk 3
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_91 :
    m9t09_04bbabb_odBoxOk 3
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_92 :
    m9t09_04bbabb_odBoxOk 3
      ⟨471, 487, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_93 :
    m9t09_04bbabb_odBoxOk 3
      ⟨487, 503, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_94 :
    m9t09_04bbabb_odBoxOk 3
      ⟨503, 519, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_95 :
    m9t09_04bbabb_odBoxOk 3
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_96 :
    m9t09_04bbabb_odBoxOk 3
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_97 :
    m9t09_04bbabb_odBoxOk 3
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_98 :
    m9t09_04bbabb_odBoxOk 3
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_99 :
    m9t09_04bbabb_odBoxOk 3
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_100 :
    m9t09_04bbabb_odBoxOk 3
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_101 :
    m9t09_04bbabb_odBoxOk 3
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_102 :
    m9t09_04bbabb_odBoxOk 3
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_103 :
    m9t09_04bbabb_odBoxOk 3
      ⟨647, 663, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_104 :
    m9t09_04bbabb_odBoxOk 3
      ⟨663, 679, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_105 :
    m9t09_04bbabb_odBoxOk 3
      ⟨679, 695, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_106 :
    m9t09_04bbabb_odBoxOk 3
      ⟨695, 727, 32, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_107 :
    m9t09_04bbabb_odBoxOk 3
      ⟨727, 759, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_108 :
    m9t09_04bbabb_odBoxOk 3
      ⟨759, 791, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_109 :
    m9t09_04bbabb_odBoxOk 3
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_110 :
    m9t09_04bbabb_odBoxOk 3
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_111 :
    m9t09_04bbabb_odBoxOk 3
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_112 :
    m9t09_04bbabb_odBoxOk 3
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_113 :
    m9t09_04bbabb_odBoxOk 3
      ⟨919, 951, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_114 :
    m9t09_04bbabb_odBoxOk 3
      ⟨951, 983, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_115 :
    m9t09_04bbabb_odBoxOk 3
      ⟨983, 1015, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_116 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1015, 1047, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_117 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_118 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1079, 1111, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_119 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1111, 1143, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_120 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1143, 1207, 32, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_121 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1207, 1271, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_122 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1271, 1335, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_123 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1335, 1399, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_124 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1399, 1463, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_125 :
    m9t09_04bbabb_odBoxOk 3
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 3
      48 1
      223 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 3
      48 1
      4 1 (m9t09_04bbabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_59 <|
  hr
private theorem m9t09_04bbabb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 3
      48 1
      1143 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 3
      48 1
      223 32 (m9t09_04bbabb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_119 <|
  hr
private theorem m9t09_04bbabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 3
      48 1
      1143 32 m9t09_04bbabb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od3_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 3
      48 1
      4 1 m9t09_04bbabb_od3_boxes = true :=
  m9t09_04bbabb_od3_ok_s0 <|
  m9t09_04bbabb_od3_ok_s1 <|
  m9t09_04bbabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
