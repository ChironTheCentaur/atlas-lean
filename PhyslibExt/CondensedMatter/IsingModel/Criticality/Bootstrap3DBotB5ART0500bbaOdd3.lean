/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.382792,1.383146]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5art5_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bba_od3_0 :
    b5art5_00bba_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_1 :
    b5art5_00bba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_2 :
    b5art5_00bba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_3 :
    b5art5_00bba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_4 :
    b5art5_00bba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_5 :
    b5art5_00bba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_6 :
    b5art5_00bba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_7 :
    b5art5_00bba_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_8 :
    b5art5_00bba_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_9 :
    b5art5_00bba_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_10 :
    b5art5_00bba_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_11 :
    b5art5_00bba_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_12 :
    b5art5_00bba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_13 :
    b5art5_00bba_odBoxOk 3
      ⟨141, 142, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_14 :
    b5art5_00bba_odBoxOk 3
      ⟨142, 143, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_15 :
    b5art5_00bba_odBoxOk 3
      ⟨286, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_16 :
    b5art5_00bba_odBoxOk 3
      ⟨287, 288, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_17 :
    b5art5_00bba_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_18 :
    b5art5_00bba_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_19 :
    b5art5_00bba_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_20 :
    b5art5_00bba_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_21 :
    b5art5_00bba_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_22 :
    b5art5_00bba_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_23 :
    b5art5_00bba_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_24 :
    b5art5_00bba_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_25 :
    b5art5_00bba_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_26 :
    b5art5_00bba_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_27 :
    b5art5_00bba_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_28 :
    b5art5_00bba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_29 :
    b5art5_00bba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_30 :
    b5art5_00bba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_31 :
    b5art5_00bba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_32 :
    b5art5_00bba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_33 :
    b5art5_00bba_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_34 :
    b5art5_00bba_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_35 :
    b5art5_00bba_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_36 :
    b5art5_00bba_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_37 :
    b5art5_00bba_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_38 :
    b5art5_00bba_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_39 :
    b5art5_00bba_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_40 :
    b5art5_00bba_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_41 :
    b5art5_00bba_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_42 :
    b5art5_00bba_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_43 :
    b5art5_00bba_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_44 :
    b5art5_00bba_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_45 :
    b5art5_00bba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_46 :
    b5art5_00bba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_47 :
    b5art5_00bba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_48 :
    b5art5_00bba_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_49 :
    b5art5_00bba_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_50 :
    b5art5_00bba_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_51 :
    b5art5_00bba_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_52 :
    b5art5_00bba_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_53 :
    b5art5_00bba_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_54 :
    b5art5_00bba_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_55 :
    b5art5_00bba_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_56 :
    b5art5_00bba_odBoxOk 3
      ⟨327, 329, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_57 :
    b5art5_00bba_odBoxOk 3
      ⟨329, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_58 :
    b5art5_00bba_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_59 :
    b5art5_00bba_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_60 :
    b5art5_00bba_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_61 :
    b5art5_00bba_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_62 :
    b5art5_00bba_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_63 :
    b5art5_00bba_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_64 :
    b5art5_00bba_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_65 :
    b5art5_00bba_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_66 :
    b5art5_00bba_odBoxOk 3
      ⟨347, 351, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_67 :
    b5art5_00bba_odBoxOk 3
      ⟨351, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_68 :
    b5art5_00bba_odBoxOk 3
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_69 :
    b5art5_00bba_odBoxOk 3
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_70 :
    b5art5_00bba_odBoxOk 3
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_71 :
    b5art5_00bba_odBoxOk 3
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_72 :
    b5art5_00bba_odBoxOk 3
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_73 :
    b5art5_00bba_odBoxOk 3
      ⟨375, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_74 :
    b5art5_00bba_odBoxOk 3
      ⟨379, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_75 :
    b5art5_00bba_odBoxOk 3
      ⟨383, 391, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_76 :
    b5art5_00bba_odBoxOk 3
      ⟨391, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_77 :
    b5art5_00bba_odBoxOk 3
      ⟨399, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_78 :
    b5art5_00bba_odBoxOk 3
      ⟨407, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_79 :
    b5art5_00bba_odBoxOk 3
      ⟨415, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_80 :
    b5art5_00bba_odBoxOk 3
      ⟨423, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_81 :
    b5art5_00bba_odBoxOk 3
      ⟨431, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_82 :
    b5art5_00bba_odBoxOk 3
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_83 :
    b5art5_00bba_odBoxOk 3
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_84 :
    b5art5_00bba_odBoxOk 3
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_85 :
    b5art5_00bba_odBoxOk 3
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_86 :
    b5art5_00bba_odBoxOk 3
      ⟨471, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_87 :
    b5art5_00bba_odBoxOk 3
      ⟨487, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_88 :
    b5art5_00bba_odBoxOk 3
      ⟨503, 519, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_89 :
    b5art5_00bba_odBoxOk 3
      ⟨519, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_90 :
    b5art5_00bba_odBoxOk 3
      ⟨535, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_91 :
    b5art5_00bba_odBoxOk 3
      ⟨551, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_92 :
    b5art5_00bba_odBoxOk 3
      ⟨567, 583, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_93 :
    b5art5_00bba_odBoxOk 3
      ⟨583, 599, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_94 :
    b5art5_00bba_odBoxOk 3
      ⟨599, 615, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_95 :
    b5art5_00bba_odBoxOk 3
      ⟨615, 631, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_96 :
    b5art5_00bba_odBoxOk 3
      ⟨631, 647, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_97 :
    b5art5_00bba_odBoxOk 3
      ⟨647, 663, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_98 :
    b5art5_00bba_odBoxOk 3
      ⟨663, 679, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_99 :
    b5art5_00bba_odBoxOk 3
      ⟨679, 695, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_100 :
    b5art5_00bba_odBoxOk 3
      ⟨695, 711, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_101 :
    b5art5_00bba_odBoxOk 3
      ⟨711, 727, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_102 :
    b5art5_00bba_odBoxOk 3
      ⟨727, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_103 :
    b5art5_00bba_odBoxOk 3
      ⟨743, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_104 :
    b5art5_00bba_odBoxOk 3
      ⟨759, 775, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_105 :
    b5art5_00bba_odBoxOk 3
      ⟨775, 791, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_106 :
    b5art5_00bba_odBoxOk 3
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_107 :
    b5art5_00bba_odBoxOk 3
      ⟨807, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_108 :
    b5art5_00bba_odBoxOk 3
      ⟨823, 839, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_109 :
    b5art5_00bba_odBoxOk 3
      ⟨839, 871, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_110 :
    b5art5_00bba_odBoxOk 3
      ⟨871, 903, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_111 :
    b5art5_00bba_odBoxOk 3
      ⟨903, 935, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_112 :
    b5art5_00bba_odBoxOk 3
      ⟨935, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_113 :
    b5art5_00bba_odBoxOk 3
      ⟨967, 999, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_114 :
    b5art5_00bba_odBoxOk 3
      ⟨999, 1031, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_115 :
    b5art5_00bba_odBoxOk 3
      ⟨1031, 1063, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_116 :
    b5art5_00bba_odBoxOk 3
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_117 :
    b5art5_00bba_odBoxOk 3
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_118 :
    b5art5_00bba_odBoxOk 3
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_119 :
    b5art5_00bba_odBoxOk 3
      ⟨1159, 1223, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_120 :
    b5art5_00bba_odBoxOk 3
      ⟨1223, 1287, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_121 :
    b5art5_00bba_odBoxOk 3
      ⟨1287, 1351, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_122 :
    b5art5_00bba_odBoxOk 3
      ⟨1351, 1415, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_123 :
    b5art5_00bba_odBoxOk 3
      ⟨1415, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_124 :
    b5art5_00bba_odBoxOk 3
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_125 :
    b5art5_00bba_odBoxOk 3
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_126 :
    b5art5_00bba_odBoxOk 3
      ⟨1607, 1735, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_127 :
    b5art5_00bba_odBoxOk 3
      ⟨1735, 1863, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_128 :
    b5art5_00bba_odBoxOk 3
      ⟨1863, 1991, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_129 :
    b5art5_00bba_odBoxOk 3
      ⟨1991, 2119, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_130 :
    b5art5_00bba_odBoxOk 3
      ⟨2119, 2247, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_131 :
    b5art5_00bba_odBoxOk 3
      ⟨2247, 2375, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_132 :
    b5art5_00bba_odBoxOk 3
      ⟨2375, 2503, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_133 :
    b5art5_00bba_odBoxOk 3
      ⟨2503, 2759, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_134 :
    b5art5_00bba_odBoxOk 3
      ⟨2759, 3015, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_135 :
    b5art5_00bba_odBoxOk 3
      ⟨3015, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 3
      48 1
      335 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 3
      48 1
      4 1 (b5art5_00bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_59 <|
  hr
private theorem b5art5_00bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 3
      48 1
      1223 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 3
      48 1
      335 64 (b5art5_00bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_119 <|
  hr
private theorem b5art5_00bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 3
      48 1
      1223 64 b5art5_00bba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od3_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 3
      48 1
      4 1 b5art5_00bba_od3_boxes = true :=
  b5art5_00bba_od3_ok_s0 <|
  b5art5_00bba_od3_ok_s1 <|
  b5art5_00bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
