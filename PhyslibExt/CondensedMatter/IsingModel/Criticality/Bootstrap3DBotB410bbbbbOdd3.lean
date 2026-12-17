/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od3_0 :
    b4_10bbbbb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_1 :
    b4_10bbbbb_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_2 :
    b4_10bbbbb_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_3 :
    b4_10bbbbb_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_4 :
    b4_10bbbbb_odBoxOk 3
      ⟨132, 133, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_5 :
    b4_10bbbbb_odBoxOk 3
      ⟨266, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_6 :
    b4_10bbbbb_odBoxOk 3
      ⟨267, 268, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_7 :
    b4_10bbbbb_odBoxOk 3
      ⟨268, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_8 :
    b4_10bbbbb_odBoxOk 3
      ⟨269, 270, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_9 :
    b4_10bbbbb_odBoxOk 3
      ⟨270, 271, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_10 :
    b4_10bbbbb_odBoxOk 3
      ⟨271, 272, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_11 :
    b4_10bbbbb_odBoxOk 3
      ⟨272, 273, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_12 :
    b4_10bbbbb_odBoxOk 3
      ⟨273, 274, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_13 :
    b4_10bbbbb_odBoxOk 3
      ⟨274, 275, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_14 :
    b4_10bbbbb_odBoxOk 3
      ⟨275, 276, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_15 :
    b4_10bbbbb_odBoxOk 3
      ⟨276, 277, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_16 :
    b4_10bbbbb_odBoxOk 3
      ⟨277, 278, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_17 :
    b4_10bbbbb_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_18 :
    b4_10bbbbb_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_19 :
    b4_10bbbbb_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_20 :
    b4_10bbbbb_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_21 :
    b4_10bbbbb_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_22 :
    b4_10bbbbb_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_23 :
    b4_10bbbbb_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_24 :
    b4_10bbbbb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_25 :
    b4_10bbbbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_26 :
    b4_10bbbbb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_27 :
    b4_10bbbbb_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_28 :
    b4_10bbbbb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_29 :
    b4_10bbbbb_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_30 :
    b4_10bbbbb_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_31 :
    b4_10bbbbb_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_32 :
    b4_10bbbbb_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_33 :
    b4_10bbbbb_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_34 :
    b4_10bbbbb_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_35 :
    b4_10bbbbb_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_36 :
    b4_10bbbbb_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_37 :
    b4_10bbbbb_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_38 :
    b4_10bbbbb_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_39 :
    b4_10bbbbb_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_40 :
    b4_10bbbbb_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_41 :
    b4_10bbbbb_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_42 :
    b4_10bbbbb_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_43 :
    b4_10bbbbb_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_44 :
    b4_10bbbbb_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_45 :
    b4_10bbbbb_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_46 :
    b4_10bbbbb_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_47 :
    b4_10bbbbb_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_48 :
    b4_10bbbbb_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_49 :
    b4_10bbbbb_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_50 :
    b4_10bbbbb_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_51 :
    b4_10bbbbb_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_52 :
    b4_10bbbbb_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_53 :
    b4_10bbbbb_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_54 :
    b4_10bbbbb_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_55 :
    b4_10bbbbb_odBoxOk 3
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_56 :
    b4_10bbbbb_odBoxOk 3
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_57 :
    b4_10bbbbb_odBoxOk 3
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_58 :
    b4_10bbbbb_odBoxOk 3
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_59 :
    b4_10bbbbb_odBoxOk 3
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_60 :
    b4_10bbbbb_odBoxOk 3
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_61 :
    b4_10bbbbb_odBoxOk 3
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_62 :
    b4_10bbbbb_odBoxOk 3
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_63 :
    b4_10bbbbb_odBoxOk 3
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_64 :
    b4_10bbbbb_odBoxOk 3
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_65 :
    b4_10bbbbb_odBoxOk 3
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_66 :
    b4_10bbbbb_odBoxOk 3
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_67 :
    b4_10bbbbb_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_68 :
    b4_10bbbbb_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_69 :
    b4_10bbbbb_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_70 :
    b4_10bbbbb_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_71 :
    b4_10bbbbb_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_72 :
    b4_10bbbbb_odBoxOk 3
      ⟨333, 335, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_73 :
    b4_10bbbbb_odBoxOk 3
      ⟨335, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_74 :
    b4_10bbbbb_odBoxOk 3
      ⟨337, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_75 :
    b4_10bbbbb_odBoxOk 3
      ⟨339, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_76 :
    b4_10bbbbb_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_77 :
    b4_10bbbbb_odBoxOk 3
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_78 :
    b4_10bbbbb_odBoxOk 3
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_79 :
    b4_10bbbbb_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_80 :
    b4_10bbbbb_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_81 :
    b4_10bbbbb_odBoxOk 3
      ⟨351, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_82 :
    b4_10bbbbb_odBoxOk 3
      ⟨355, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_83 :
    b4_10bbbbb_odBoxOk 3
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_84 :
    b4_10bbbbb_odBoxOk 3
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_85 :
    b4_10bbbbb_odBoxOk 3
      ⟨367, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_86 :
    b4_10bbbbb_odBoxOk 3
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_87 :
    b4_10bbbbb_odBoxOk 3
      ⟨375, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_88 :
    b4_10bbbbb_odBoxOk 3
      ⟨379, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_89 :
    b4_10bbbbb_odBoxOk 3
      ⟨383, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_90 :
    b4_10bbbbb_odBoxOk 3
      ⟨387, 391, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_91 :
    b4_10bbbbb_odBoxOk 3
      ⟨391, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_92 :
    b4_10bbbbb_odBoxOk 3
      ⟨399, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_93 :
    b4_10bbbbb_odBoxOk 3
      ⟨407, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_94 :
    b4_10bbbbb_odBoxOk 3
      ⟨415, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_95 :
    b4_10bbbbb_odBoxOk 3
      ⟨423, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_96 :
    b4_10bbbbb_odBoxOk 3
      ⟨431, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_97 :
    b4_10bbbbb_odBoxOk 3
      ⟨439, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_98 :
    b4_10bbbbb_odBoxOk 3
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_99 :
    b4_10bbbbb_odBoxOk 3
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_100 :
    b4_10bbbbb_odBoxOk 3
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_101 :
    b4_10bbbbb_odBoxOk 3
      ⟨471, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_102 :
    b4_10bbbbb_odBoxOk 3
      ⟨479, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_103 :
    b4_10bbbbb_odBoxOk 3
      ⟨487, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_104 :
    b4_10bbbbb_odBoxOk 3
      ⟨503, 519, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_105 :
    b4_10bbbbb_odBoxOk 3
      ⟨519, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_106 :
    b4_10bbbbb_odBoxOk 3
      ⟨535, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_107 :
    b4_10bbbbb_odBoxOk 3
      ⟨551, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_108 :
    b4_10bbbbb_odBoxOk 3
      ⟨567, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_109 :
    b4_10bbbbb_odBoxOk 3
      ⟨583, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_110 :
    b4_10bbbbb_odBoxOk 3
      ⟨599, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_111 :
    b4_10bbbbb_odBoxOk 3
      ⟨615, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_112 :
    b4_10bbbbb_odBoxOk 3
      ⟨631, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_113 :
    b4_10bbbbb_odBoxOk 3
      ⟨647, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_114 :
    b4_10bbbbb_odBoxOk 3
      ⟨663, 679, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_115 :
    b4_10bbbbb_odBoxOk 3
      ⟨679, 695, 64, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_116 :
    b4_10bbbbb_odBoxOk 3
      ⟨695, 711, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_117 :
    b4_10bbbbb_odBoxOk 3
      ⟨711, 727, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_118 :
    b4_10bbbbb_odBoxOk 3
      ⟨727, 743, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_119 :
    b4_10bbbbb_odBoxOk 3
      ⟨743, 759, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_120 :
    b4_10bbbbb_odBoxOk 3
      ⟨759, 775, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_121 :
    b4_10bbbbb_odBoxOk 3
      ⟨775, 791, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_122 :
    b4_10bbbbb_odBoxOk 3
      ⟨791, 807, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_123 :
    b4_10bbbbb_odBoxOk 3
      ⟨807, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_124 :
    b4_10bbbbb_odBoxOk 3
      ⟨823, 839, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_125 :
    b4_10bbbbb_odBoxOk 3
      ⟨839, 855, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_126 :
    b4_10bbbbb_odBoxOk 3
      ⟨855, 871, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_127 :
    b4_10bbbbb_odBoxOk 3
      ⟨871, 887, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_128 :
    b4_10bbbbb_odBoxOk 3
      ⟨887, 903, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_129 :
    b4_10bbbbb_odBoxOk 3
      ⟨903, 935, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_130 :
    b4_10bbbbb_odBoxOk 3
      ⟨935, 967, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_131 :
    b4_10bbbbb_odBoxOk 3
      ⟨967, 999, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_132 :
    b4_10bbbbb_odBoxOk 3
      ⟨999, 1031, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_133 :
    b4_10bbbbb_odBoxOk 3
      ⟨1031, 1063, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_134 :
    b4_10bbbbb_odBoxOk 3
      ⟨1063, 1095, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_135 :
    b4_10bbbbb_odBoxOk 3
      ⟨1095, 1127, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_136 :
    b4_10bbbbb_odBoxOk 3
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_137 :
    b4_10bbbbb_odBoxOk 3
      ⟨1159, 1191, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_138 :
    b4_10bbbbb_odBoxOk 3
      ⟨1191, 1223, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_139 :
    b4_10bbbbb_odBoxOk 3
      ⟨1223, 1255, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_140 :
    b4_10bbbbb_odBoxOk 3
      ⟨1255, 1287, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_141 :
    b4_10bbbbb_odBoxOk 3
      ⟨1287, 1351, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_142 :
    b4_10bbbbb_odBoxOk 3
      ⟨1351, 1415, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_143 :
    b4_10bbbbb_odBoxOk 3
      ⟨1415, 1479, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_144 :
    b4_10bbbbb_odBoxOk 3
      ⟨1479, 1543, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_145 :
    b4_10bbbbb_odBoxOk 3
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_146 :
    b4_10bbbbb_odBoxOk 3
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_147 :
    b4_10bbbbb_odBoxOk 3
      ⟨1671, 1735, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_148 :
    b4_10bbbbb_odBoxOk 3
      ⟨1735, 1799, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_149 :
    b4_10bbbbb_odBoxOk 3
      ⟨1799, 1863, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_150 :
    b4_10bbbbb_odBoxOk 3
      ⟨1863, 1927, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_151 :
    b4_10bbbbb_odBoxOk 3
      ⟨1927, 2055, 64, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_152 :
    b4_10bbbbb_odBoxOk 3
      ⟨2055, 2183, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_153 :
    b4_10bbbbb_odBoxOk 3
      ⟨2183, 2311, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_154 :
    b4_10bbbbb_odBoxOk 3
      ⟨2311, 2439, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_155 :
    b4_10bbbbb_odBoxOk 3
      ⟨2439, 2567, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_156 :
    b4_10bbbbb_odBoxOk 3
      ⟨2567, 2695, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_157 :
    b4_10bbbbb_odBoxOk 3
      ⟨2695, 2823, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_158 :
    b4_10bbbbb_odBoxOk 3
      ⟨5646, 5895, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_159 :
    b4_10bbbbb_odBoxOk 3
      ⟨5895, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 3
      48 1
      321 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 3
      48 1
      4 1 (b4_10bbbbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_59 <|
  hr
private theorem b4_10bbbbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 3
      48 1
      759 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 3
      48 1
      321 64 (b4_10bbbbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_119 <|
  hr
private theorem b4_10bbbbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 3
      48 1
      759 64 b4_10bbbbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od3_159 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 3
      48 1
      4 1 b4_10bbbbb_od3_boxes = true :=
  b4_10bbbbb_od3_ok_s0 <|
  b4_10bbbbb_od3_ok_s1 <|
  b4_10bbbbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
