/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM00Core

/-!
# Mixed Odd Chunk 5 for `[0.5175,0.517625]x[1.3993,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6rsm_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_00_od5_0 :
    b6rsm_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_1 :
    b6rsm_00_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_2 :
    b6rsm_00_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_3 :
    b6rsm_00_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_4 :
    b6rsm_00_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_5 :
    b6rsm_00_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_6 :
    b6rsm_00_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_7 :
    b6rsm_00_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_8 :
    b6rsm_00_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_9 :
    b6rsm_00_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_10 :
    b6rsm_00_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_11 :
    b6rsm_00_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_12 :
    b6rsm_00_odBoxOk 5
      ⟨411, 412, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_13 :
    b6rsm_00_odBoxOk 5
      ⟨412, 413, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_14 :
    b6rsm_00_odBoxOk 5
      ⟨413, 414, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_15 :
    b6rsm_00_odBoxOk 5
      ⟨414, 415, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_16 :
    b6rsm_00_odBoxOk 5
      ⟨415, 416, 64, 42, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_17 :
    b6rsm_00_odBoxOk 5
      ⟨832, 833, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_18 :
    b6rsm_00_odBoxOk 5
      ⟨833, 834, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_19 :
    b6rsm_00_odBoxOk 5
      ⟨834, 835, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_20 :
    b6rsm_00_odBoxOk 5
      ⟨835, 836, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_21 :
    b6rsm_00_odBoxOk 5
      ⟨836, 837, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_22 :
    b6rsm_00_odBoxOk 5
      ⟨837, 838, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_23 :
    b6rsm_00_odBoxOk 5
      ⟨838, 839, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_24 :
    b6rsm_00_odBoxOk 5
      ⟨839, 840, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_25 :
    b6rsm_00_odBoxOk 5
      ⟨840, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_26 :
    b6rsm_00_odBoxOk 5
      ⟨841, 842, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_27 :
    b6rsm_00_odBoxOk 5
      ⟨421, 422, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_28 :
    b6rsm_00_odBoxOk 5
      ⟨422, 423, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_29 :
    b6rsm_00_odBoxOk 5
      ⟨423, 424, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_30 :
    b6rsm_00_odBoxOk 5
      ⟨424, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_31 :
    b6rsm_00_odBoxOk 5
      ⟨425, 426, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_32 :
    b6rsm_00_odBoxOk 5
      ⟨426, 427, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_33 :
    b6rsm_00_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_34 :
    b6rsm_00_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_35 :
    b6rsm_00_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_36 :
    b6rsm_00_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_37 :
    b6rsm_00_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_38 :
    b6rsm_00_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_39 :
    b6rsm_00_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_40 :
    b6rsm_00_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_41 :
    b6rsm_00_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_42 :
    b6rsm_00_odBoxOk 5
      ⟨436, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_43 :
    b6rsm_00_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_44 :
    b6rsm_00_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_45 :
    b6rsm_00_odBoxOk 5
      ⟨439, 440, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_46 :
    b6rsm_00_odBoxOk 5
      ⟨440, 441, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_47 :
    b6rsm_00_odBoxOk 5
      ⟨441, 442, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_48 :
    b6rsm_00_odBoxOk 5
      ⟨442, 443, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_49 :
    b6rsm_00_odBoxOk 5
      ⟨886, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_50 :
    b6rsm_00_odBoxOk 5
      ⟨887, 888, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_51 :
    b6rsm_00_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_52 :
    b6rsm_00_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_53 :
    b6rsm_00_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_54 :
    b6rsm_00_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_55 :
    b6rsm_00_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_56 :
    b6rsm_00_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_57 :
    b6rsm_00_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_58 :
    b6rsm_00_odBoxOk 5
      ⟨895, 896, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_59 :
    b6rsm_00_odBoxOk 5
      ⟨448, 449, 64, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_60 :
    b6rsm_00_odBoxOk 5
      ⟨449, 450, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_61 :
    b6rsm_00_odBoxOk 5
      ⟨450, 451, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_62 :
    b6rsm_00_odBoxOk 5
      ⟨451, 452, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_63 :
    b6rsm_00_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_64 :
    b6rsm_00_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_65 :
    b6rsm_00_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_66 :
    b6rsm_00_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_67 :
    b6rsm_00_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_68 :
    b6rsm_00_odBoxOk 5
      ⟨457, 459, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_69 :
    b6rsm_00_odBoxOk 5
      ⟨459, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_70 :
    b6rsm_00_odBoxOk 5
      ⟨461, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_71 :
    b6rsm_00_odBoxOk 5
      ⟨463, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_72 :
    b6rsm_00_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_73 :
    b6rsm_00_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_74 :
    b6rsm_00_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_75 :
    b6rsm_00_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_76 :
    b6rsm_00_odBoxOk 5
      ⟨473, 477, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_77 :
    b6rsm_00_odBoxOk 5
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_78 :
    b6rsm_00_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_79 :
    b6rsm_00_odBoxOk 5
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_80 :
    b6rsm_00_odBoxOk 5
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_81 :
    b6rsm_00_odBoxOk 5
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_82 :
    b6rsm_00_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_83 :
    b6rsm_00_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_84 :
    b6rsm_00_odBoxOk 5
      ⟨505, 513, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_85 :
    b6rsm_00_odBoxOk 5
      ⟨513, 521, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_86 :
    b6rsm_00_odBoxOk 5
      ⟨521, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_87 :
    b6rsm_00_odBoxOk 5
      ⟨529, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_88 :
    b6rsm_00_odBoxOk 5
      ⟨537, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_89 :
    b6rsm_00_odBoxOk 5
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_90 :
    b6rsm_00_odBoxOk 5
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_91 :
    b6rsm_00_odBoxOk 5
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_92 :
    b6rsm_00_odBoxOk 5
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_93 :
    b6rsm_00_odBoxOk 5
      ⟨577, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_94 :
    b6rsm_00_odBoxOk 5
      ⟨593, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_95 :
    b6rsm_00_odBoxOk 5
      ⟨609, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_96 :
    b6rsm_00_odBoxOk 5
      ⟨625, 641, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_97 :
    b6rsm_00_odBoxOk 5
      ⟨641, 657, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_98 :
    b6rsm_00_odBoxOk 5
      ⟨657, 673, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_99 :
    b6rsm_00_odBoxOk 5
      ⟨673, 689, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_100 :
    b6rsm_00_odBoxOk 5
      ⟨689, 705, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_101 :
    b6rsm_00_odBoxOk 5
      ⟨705, 721, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_102 :
    b6rsm_00_odBoxOk 5
      ⟨721, 737, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_103 :
    b6rsm_00_odBoxOk 5
      ⟨737, 753, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_104 :
    b6rsm_00_odBoxOk 5
      ⟨753, 769, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_105 :
    b6rsm_00_odBoxOk 5
      ⟨769, 801, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_106 :
    b6rsm_00_odBoxOk 5
      ⟨801, 833, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_107 :
    b6rsm_00_odBoxOk 5
      ⟨833, 865, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_108 :
    b6rsm_00_odBoxOk 5
      ⟨865, 897, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_109 :
    b6rsm_00_odBoxOk 5
      ⟨897, 929, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_110 :
    b6rsm_00_odBoxOk 5
      ⟨929, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_111 :
    b6rsm_00_odBoxOk 5
      ⟨961, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_112 :
    b6rsm_00_odBoxOk 5
      ⟨993, 1025, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_113 :
    b6rsm_00_odBoxOk 5
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_114 :
    b6rsm_00_odBoxOk 5
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_115 :
    b6rsm_00_odBoxOk 5
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_116 :
    b6rsm_00_odBoxOk 5
      ⟨1121, 1153, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_117 :
    b6rsm_00_odBoxOk 5
      ⟨1153, 1185, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_118 :
    b6rsm_00_odBoxOk 5
      ⟨1185, 1249, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_119 :
    b6rsm_00_odBoxOk 5
      ⟨1249, 1313, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_120 :
    b6rsm_00_odBoxOk 5
      ⟨1313, 1377, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_121 :
    b6rsm_00_odBoxOk 5
      ⟨1377, 1441, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_122 :
    b6rsm_00_odBoxOk 5
      ⟨1441, 1505, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_123 :
    b6rsm_00_odBoxOk 5
      ⟨1505, 1569, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_124 :
    b6rsm_00_odBoxOk 5
      ⟨1569, 1633, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_125 :
    b6rsm_00_odBoxOk 5
      ⟨1633, 1697, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_126 :
    b6rsm_00_odBoxOk 5
      ⟨1697, 1761, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_127 :
    b6rsm_00_odBoxOk 5
      ⟨1761, 1825, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_128 :
    b6rsm_00_odBoxOk 5
      ⟨1825, 1889, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_129 :
    b6rsm_00_odBoxOk 5
      ⟨1889, 2017, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_130 :
    b6rsm_00_odBoxOk 5
      ⟨2017, 2145, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_131 :
    b6rsm_00_odBoxOk 5
      ⟨2145, 2273, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_132 :
    b6rsm_00_odBoxOk 5
      ⟨2273, 2401, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_133 :
    b6rsm_00_odBoxOk 5
      ⟨2401, 2529, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_134 :
    b6rsm_00_odBoxOk 5
      ⟨2529, 2657, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_135 :
    b6rsm_00_odBoxOk 5
      ⟨2657, 2785, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_136 :
    b6rsm_00_odBoxOk 5
      ⟨2785, 2913, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_137 :
    b6rsm_00_odBoxOk 5
      ⟨2913, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_00_pPos b6rsm_00_pNeg b6rsm_00_pPosCol b6rsm_00_pNegCol
      20700 20705 55972 55980 40000 5
      48 1
      449 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_00_pPos b6rsm_00_pNeg b6rsm_00_pPosCol b6rsm_00_pNegCol
      20700 20705 55972 55980 40000 5
      48 1
      6 1 (b6rsm_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_59 <|
  hr
private theorem b6rsm_00_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_00_pPos b6rsm_00_pNeg b6rsm_00_pPosCol b6rsm_00_pNegCol
      20700 20705 55972 55980 40000 5
      48 1
      1313 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_00_pPos b6rsm_00_pNeg b6rsm_00_pPosCol b6rsm_00_pNegCol
      20700 20705 55972 55980 40000 5
      48 1
      449 64 (b6rsm_00_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_119 <|
  hr
private theorem b6rsm_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_00_pPos b6rsm_00_pNeg b6rsm_00_pPosCol b6rsm_00_pNegCol
      20700 20705 55972 55980 40000 5
      48 1
      1313 64 b6rsm_00_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_00_od5_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_00_pPos b6rsm_00_pNeg b6rsm_00_pPosCol b6rsm_00_pNegCol
      20700 20705 55972 55980 40000 5
      48 1
      6 1 b6rsm_00_od5_boxes = true :=
  b6rsm_00_od5_ok_s0 <|
  b6rsm_00_od5_ok_s1 <|
  b6rsm_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
