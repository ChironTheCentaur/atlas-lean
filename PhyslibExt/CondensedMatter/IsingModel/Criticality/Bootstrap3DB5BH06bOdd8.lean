/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06bCore

/-!
# Mixed Odd Chunk 8 for `[0.51805,0.5184]x[1.389875,1.390688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b5bh_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_06b_od8_0 :
    b5bh_06b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_1 :
    b5bh_06b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_2 :
    b5bh_06b_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_3 :
    b5bh_06b_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_4 :
    b5bh_06b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_5 :
    b5bh_06b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_6 :
    b5bh_06b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_7 :
    b5bh_06b_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_8 :
    b5bh_06b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_9 :
    b5bh_06b_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_10 :
    b5bh_06b_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_11 :
    b5bh_06b_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_12 :
    b5bh_06b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_13 :
    b5bh_06b_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_14 :
    b5bh_06b_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_15 :
    b5bh_06b_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_16 :
    b5bh_06b_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_17 :
    b5bh_06b_odBoxOk 8
      ⟨648, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_18 :
    b5bh_06b_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_19 :
    b5bh_06b_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_20 :
    b5bh_06b_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_21 :
    b5bh_06b_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_22 :
    b5bh_06b_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_23 :
    b5bh_06b_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_24 :
    b5bh_06b_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_25 :
    b5bh_06b_odBoxOk 8
      ⟨656, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_26 :
    b5bh_06b_odBoxOk 8
      ⟨657, 658, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_27 :
    b5bh_06b_odBoxOk 8
      ⟨329, 330, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_28 :
    b5bh_06b_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_29 :
    b5bh_06b_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_30 :
    b5bh_06b_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_31 :
    b5bh_06b_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_32 :
    b5bh_06b_odBoxOk 8
      ⟨334, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_33 :
    b5bh_06b_odBoxOk 8
      ⟨335, 336, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_34 :
    b5bh_06b_odBoxOk 8
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_35 :
    b5bh_06b_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_36 :
    b5bh_06b_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_37 :
    b5bh_06b_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_38 :
    b5bh_06b_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_39 :
    b5bh_06b_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_40 :
    b5bh_06b_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_41 :
    b5bh_06b_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_42 :
    b5bh_06b_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_43 :
    b5bh_06b_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_44 :
    b5bh_06b_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_45 :
    b5bh_06b_odBoxOk 8
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_46 :
    b5bh_06b_odBoxOk 8
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_47 :
    b5bh_06b_odBoxOk 8
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_48 :
    b5bh_06b_odBoxOk 8
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_49 :
    b5bh_06b_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_50 :
    b5bh_06b_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_51 :
    b5bh_06b_odBoxOk 8
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_52 :
    b5bh_06b_odBoxOk 8
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_53 :
    b5bh_06b_odBoxOk 8
      ⟨195, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_54 :
    b5bh_06b_odBoxOk 8
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_55 :
    b5bh_06b_odBoxOk 8
      ⟨199, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_56 :
    b5bh_06b_odBoxOk 8
      ⟨201, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_57 :
    b5bh_06b_odBoxOk 8
      ⟨203, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_58 :
    b5bh_06b_odBoxOk 8
      ⟨205, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_59 :
    b5bh_06b_odBoxOk 8
      ⟨207, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_60 :
    b5bh_06b_odBoxOk 8
      ⟨209, 211, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_61 :
    b5bh_06b_odBoxOk 8
      ⟨211, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_62 :
    b5bh_06b_odBoxOk 8
      ⟨213, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_63 :
    b5bh_06b_odBoxOk 8
      ⟨215, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_64 :
    b5bh_06b_odBoxOk 8
      ⟨217, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_65 :
    b5bh_06b_odBoxOk 8
      ⟨219, 223, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_66 :
    b5bh_06b_odBoxOk 8
      ⟨223, 227, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_67 :
    b5bh_06b_odBoxOk 8
      ⟨227, 231, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_68 :
    b5bh_06b_odBoxOk 8
      ⟨231, 235, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_69 :
    b5bh_06b_odBoxOk 8
      ⟨235, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_70 :
    b5bh_06b_odBoxOk 8
      ⟨239, 243, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_71 :
    b5bh_06b_odBoxOk 8
      ⟨243, 247, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_72 :
    b5bh_06b_odBoxOk 8
      ⟨247, 251, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_73 :
    b5bh_06b_odBoxOk 8
      ⟨251, 255, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_74 :
    b5bh_06b_odBoxOk 8
      ⟨255, 259, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_75 :
    b5bh_06b_odBoxOk 8
      ⟨259, 263, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_76 :
    b5bh_06b_odBoxOk 8
      ⟨263, 267, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_77 :
    b5bh_06b_odBoxOk 8
      ⟨267, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_78 :
    b5bh_06b_odBoxOk 8
      ⟨271, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_79 :
    b5bh_06b_odBoxOk 8
      ⟨275, 279, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_80 :
    b5bh_06b_odBoxOk 8
      ⟨279, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_81 :
    b5bh_06b_odBoxOk 8
      ⟨283, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_82 :
    b5bh_06b_odBoxOk 8
      ⟨287, 295, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_83 :
    b5bh_06b_odBoxOk 8
      ⟨295, 303, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_84 :
    b5bh_06b_odBoxOk 8
      ⟨303, 311, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_85 :
    b5bh_06b_odBoxOk 8
      ⟨311, 319, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_86 :
    b5bh_06b_odBoxOk 8
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_87 :
    b5bh_06b_odBoxOk 8
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_88 :
    b5bh_06b_odBoxOk 8
      ⟨335, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_89 :
    b5bh_06b_odBoxOk 8
      ⟨343, 351, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_90 :
    b5bh_06b_odBoxOk 8
      ⟨351, 359, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_91 :
    b5bh_06b_odBoxOk 8
      ⟨359, 367, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_92 :
    b5bh_06b_odBoxOk 8
      ⟨367, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_93 :
    b5bh_06b_odBoxOk 8
      ⟨375, 383, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_94 :
    b5bh_06b_odBoxOk 8
      ⟨383, 391, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_95 :
    b5bh_06b_odBoxOk 8
      ⟨391, 399, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_96 :
    b5bh_06b_odBoxOk 8
      ⟨399, 407, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_97 :
    b5bh_06b_odBoxOk 8
      ⟨407, 423, 16, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_98 :
    b5bh_06b_odBoxOk 8
      ⟨423, 439, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_99 :
    b5bh_06b_odBoxOk 8
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_100 :
    b5bh_06b_odBoxOk 8
      ⟨455, 471, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_101 :
    b5bh_06b_odBoxOk 8
      ⟨471, 487, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_102 :
    b5bh_06b_odBoxOk 8
      ⟨487, 503, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_103 :
    b5bh_06b_odBoxOk 8
      ⟨503, 519, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_104 :
    b5bh_06b_odBoxOk 8
      ⟨519, 535, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_105 :
    b5bh_06b_odBoxOk 8
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_106 :
    b5bh_06b_odBoxOk 8
      ⟨551, 567, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_107 :
    b5bh_06b_odBoxOk 8
      ⟨567, 583, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_108 :
    b5bh_06b_odBoxOk 8
      ⟨583, 599, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_109 :
    b5bh_06b_odBoxOk 8
      ⟨599, 615, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_110 :
    b5bh_06b_odBoxOk 8
      ⟨615, 631, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_111 :
    b5bh_06b_odBoxOk 8
      ⟨631, 647, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_112 :
    b5bh_06b_odBoxOk 8
      ⟨647, 679, 16, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_113 :
    b5bh_06b_odBoxOk 8
      ⟨679, 711, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_114 :
    b5bh_06b_odBoxOk 8
      ⟨1422, 1479, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_115 :
    b5bh_06b_odBoxOk 8
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 8
      48 1
      209 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 8
      48 1
      9 1 (b5bh_06b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_59 <|
  hr
private theorem b5bh_06b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 8
      48 1
      209 16 b5bh_06b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od8_115 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_06b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 8
      48 1
      9 1 b5bh_06b_od8_boxes = true :=
  b5bh_06b_od8_ok_s0 <|
  b5bh_06b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
