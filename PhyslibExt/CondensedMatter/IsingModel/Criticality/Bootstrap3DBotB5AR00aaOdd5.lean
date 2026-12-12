/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00aaCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.51805]x[1.375,1.375708]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5ar_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_00aa_od5_0 :
    b5ar_00aa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_1 :
    b5ar_00aa_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_2 :
    b5ar_00aa_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_3 :
    b5ar_00aa_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_4 :
    b5ar_00aa_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_5 :
    b5ar_00aa_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_6 :
    b5ar_00aa_odBoxOk 5
      ⟨200, 201, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_7 :
    b5ar_00aa_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_8 :
    b5ar_00aa_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_9 :
    b5ar_00aa_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_10 :
    b5ar_00aa_odBoxOk 5
      ⟨405, 406, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_11 :
    b5ar_00aa_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_12 :
    b5ar_00aa_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_13 :
    b5ar_00aa_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_14 :
    b5ar_00aa_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_15 :
    b5ar_00aa_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_16 :
    b5ar_00aa_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_17 :
    b5ar_00aa_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_18 :
    b5ar_00aa_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_19 :
    b5ar_00aa_odBoxOk 5
      ⟨414, 415, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_20 :
    b5ar_00aa_odBoxOk 5
      ⟨415, 417, 64, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_21 :
    b5ar_00aa_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_22 :
    b5ar_00aa_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_23 :
    b5ar_00aa_odBoxOk 5
      ⟨419, 421, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_24 :
    b5ar_00aa_odBoxOk 5
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_25 :
    b5ar_00aa_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_26 :
    b5ar_00aa_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_27 :
    b5ar_00aa_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_28 :
    b5ar_00aa_odBoxOk 5
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_29 :
    b5ar_00aa_odBoxOk 5
      ⟨431, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_30 :
    b5ar_00aa_odBoxOk 5
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_31 :
    b5ar_00aa_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_32 :
    b5ar_00aa_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_33 :
    b5ar_00aa_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_34 :
    b5ar_00aa_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_35 :
    b5ar_00aa_odBoxOk 5
      ⟨443, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_36 :
    b5ar_00aa_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_37 :
    b5ar_00aa_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_38 :
    b5ar_00aa_odBoxOk 5
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_39 :
    b5ar_00aa_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_40 :
    b5ar_00aa_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_41 :
    b5ar_00aa_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_42 :
    b5ar_00aa_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_43 :
    b5ar_00aa_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_44 :
    b5ar_00aa_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_45 :
    b5ar_00aa_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_46 :
    b5ar_00aa_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_47 :
    b5ar_00aa_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_48 :
    b5ar_00aa_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_49 :
    b5ar_00aa_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_50 :
    b5ar_00aa_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_51 :
    b5ar_00aa_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_52 :
    b5ar_00aa_odBoxOk 5
      ⟨461, 463, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_53 :
    b5ar_00aa_odBoxOk 5
      ⟨463, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_54 :
    b5ar_00aa_odBoxOk 5
      ⟨465, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_55 :
    b5ar_00aa_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_56 :
    b5ar_00aa_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_57 :
    b5ar_00aa_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_58 :
    b5ar_00aa_odBoxOk 5
      ⟨473, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_59 :
    b5ar_00aa_odBoxOk 5
      ⟨475, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_60 :
    b5ar_00aa_odBoxOk 5
      ⟨477, 481, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_61 :
    b5ar_00aa_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_62 :
    b5ar_00aa_odBoxOk 5
      ⟨485, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_63 :
    b5ar_00aa_odBoxOk 5
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_64 :
    b5ar_00aa_odBoxOk 5
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_65 :
    b5ar_00aa_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_66 :
    b5ar_00aa_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_67 :
    b5ar_00aa_odBoxOk 5
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_68 :
    b5ar_00aa_odBoxOk 5
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_69 :
    b5ar_00aa_odBoxOk 5
      ⟨513, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_70 :
    b5ar_00aa_odBoxOk 5
      ⟨521, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_71 :
    b5ar_00aa_odBoxOk 5
      ⟨529, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_72 :
    b5ar_00aa_odBoxOk 5
      ⟨537, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_73 :
    b5ar_00aa_odBoxOk 5
      ⟨545, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_74 :
    b5ar_00aa_odBoxOk 5
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_75 :
    b5ar_00aa_odBoxOk 5
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_76 :
    b5ar_00aa_odBoxOk 5
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_77 :
    b5ar_00aa_odBoxOk 5
      ⟨577, 585, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_78 :
    b5ar_00aa_odBoxOk 5
      ⟨585, 593, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_79 :
    b5ar_00aa_odBoxOk 5
      ⟨593, 609, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_80 :
    b5ar_00aa_odBoxOk 5
      ⟨609, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_81 :
    b5ar_00aa_odBoxOk 5
      ⟨625, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_82 :
    b5ar_00aa_odBoxOk 5
      ⟨641, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_83 :
    b5ar_00aa_odBoxOk 5
      ⟨657, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_84 :
    b5ar_00aa_odBoxOk 5
      ⟨673, 689, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_85 :
    b5ar_00aa_odBoxOk 5
      ⟨689, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_86 :
    b5ar_00aa_odBoxOk 5
      ⟨705, 721, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_87 :
    b5ar_00aa_odBoxOk 5
      ⟨721, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_88 :
    b5ar_00aa_odBoxOk 5
      ⟨737, 753, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_89 :
    b5ar_00aa_odBoxOk 5
      ⟨753, 769, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_90 :
    b5ar_00aa_odBoxOk 5
      ⟨769, 785, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_91 :
    b5ar_00aa_odBoxOk 5
      ⟨785, 801, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_92 :
    b5ar_00aa_odBoxOk 5
      ⟨801, 817, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_93 :
    b5ar_00aa_odBoxOk 5
      ⟨817, 833, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_94 :
    b5ar_00aa_odBoxOk 5
      ⟨833, 865, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_95 :
    b5ar_00aa_odBoxOk 5
      ⟨865, 897, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_96 :
    b5ar_00aa_odBoxOk 5
      ⟨897, 929, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_97 :
    b5ar_00aa_odBoxOk 5
      ⟨929, 961, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_98 :
    b5ar_00aa_odBoxOk 5
      ⟨961, 993, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_99 :
    b5ar_00aa_odBoxOk 5
      ⟨993, 1025, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_100 :
    b5ar_00aa_odBoxOk 5
      ⟨1025, 1057, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_101 :
    b5ar_00aa_odBoxOk 5
      ⟨1057, 1089, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_102 :
    b5ar_00aa_odBoxOk 5
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_103 :
    b5ar_00aa_odBoxOk 5
      ⟨1121, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_104 :
    b5ar_00aa_odBoxOk 5
      ⟨1153, 1217, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_105 :
    b5ar_00aa_odBoxOk 5
      ⟨1217, 1281, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_106 :
    b5ar_00aa_odBoxOk 5
      ⟨1281, 1345, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_107 :
    b5ar_00aa_odBoxOk 5
      ⟨1345, 1409, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_108 :
    b5ar_00aa_odBoxOk 5
      ⟨1409, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_109 :
    b5ar_00aa_odBoxOk 5
      ⟨1473, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_110 :
    b5ar_00aa_odBoxOk 5
      ⟨1537, 1601, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_111 :
    b5ar_00aa_odBoxOk 5
      ⟨1601, 1665, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_112 :
    b5ar_00aa_odBoxOk 5
      ⟨1665, 1793, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_113 :
    b5ar_00aa_odBoxOk 5
      ⟨1793, 1921, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_114 :
    b5ar_00aa_odBoxOk 5
      ⟨1921, 2049, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_115 :
    b5ar_00aa_odBoxOk 5
      ⟨2049, 2177, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_116 :
    b5ar_00aa_odBoxOk 5
      ⟨2177, 2305, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_117 :
    b5ar_00aa_odBoxOk 5
      ⟨2305, 2433, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_118 :
    b5ar_00aa_odBoxOk 5
      ⟨2433, 2561, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_119 :
    b5ar_00aa_odBoxOk 5
      ⟨2561, 2817, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_120 :
    b5ar_00aa_odBoxOk 5
      ⟨2817, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00aa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aa_pPos b5ar_00aa_pNeg b5ar_00aa_pPosCol b5ar_00aa_pNegCol
      62124 62166 165000 165085 120000 5
      48 1
      477 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aa_pPos b5ar_00aa_pNeg b5ar_00aa_pPosCol b5ar_00aa_pNegCol
      62124 62166 165000 165085 120000 5
      48 1
      6 1 (b5ar_00aa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_59 <|
  hr
private theorem b5ar_00aa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aa_pPos b5ar_00aa_pNeg b5ar_00aa_pPosCol b5ar_00aa_pNegCol
      62124 62166 165000 165085 120000 5
      48 1
      2817 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aa_pPos b5ar_00aa_pNeg b5ar_00aa_pPosCol b5ar_00aa_pNegCol
      62124 62166 165000 165085 120000 5
      48 1
      477 64 (b5ar_00aa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_119 <|
  hr
private theorem b5ar_00aa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aa_pPos b5ar_00aa_pNeg b5ar_00aa_pPosCol b5ar_00aa_pNegCol
      62124 62166 165000 165085 120000 5
      48 1
      2817 64 b5ar_00aa_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00aa_od5_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_00aa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00aa_pPos b5ar_00aa_pNeg b5ar_00aa_pPosCol b5ar_00aa_pNegCol
      62124 62166 165000 165085 120000 5
      48 1
      6 1 b5ar_00aa_od5_boxes = true :=
  b5ar_00aa_od5_ok_s0 <|
  b5ar_00aa_od5_ok_s1 <|
  b5ar_00aa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
