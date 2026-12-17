/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B00aabCore

/-!
# Mixed Odd Chunk 5 for `[0.5155,0.516]x[1.28,1.28125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m8b_00aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_00aab_od5_0 :
    m8b_00aab_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_1 :
    m8b_00aab_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_2 :
    m8b_00aab_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_3 :
    m8b_00aab_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_4 :
    m8b_00aab_odBoxOk 5
      ⟨199, 200, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_5 :
    m8b_00aab_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_6 :
    m8b_00aab_odBoxOk 5
      ⟨201, 202, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_7 :
    m8b_00aab_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_8 :
    m8b_00aab_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_9 :
    m8b_00aab_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_10 :
    m8b_00aab_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_11 :
    m8b_00aab_odBoxOk 5
      ⟨206, 207, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_12 :
    m8b_00aab_odBoxOk 5
      ⟨207, 208, 32, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_13 :
    m8b_00aab_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_14 :
    m8b_00aab_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_15 :
    m8b_00aab_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_16 :
    m8b_00aab_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_17 :
    m8b_00aab_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_18 :
    m8b_00aab_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_19 :
    m8b_00aab_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_20 :
    m8b_00aab_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_21 :
    m8b_00aab_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_22 :
    m8b_00aab_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_23 :
    m8b_00aab_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_24 :
    m8b_00aab_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_25 :
    m8b_00aab_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_26 :
    m8b_00aab_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_27 :
    m8b_00aab_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_28 :
    m8b_00aab_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_29 :
    m8b_00aab_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_30 :
    m8b_00aab_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_31 :
    m8b_00aab_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_32 :
    m8b_00aab_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_33 :
    m8b_00aab_odBoxOk 5
      ⟨436, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_34 :
    m8b_00aab_odBoxOk 5
      ⟨437, 439, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_35 :
    m8b_00aab_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_36 :
    m8b_00aab_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_37 :
    m8b_00aab_odBoxOk 5
      ⟨443, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_38 :
    m8b_00aab_odBoxOk 5
      ⟨445, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_39 :
    m8b_00aab_odBoxOk 5
      ⟨447, 449, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_40 :
    m8b_00aab_odBoxOk 5
      ⟨449, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_41 :
    m8b_00aab_odBoxOk 5
      ⟨451, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_42 :
    m8b_00aab_odBoxOk 5
      ⟨453, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_43 :
    m8b_00aab_odBoxOk 5
      ⟨455, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_44 :
    m8b_00aab_odBoxOk 5
      ⟨457, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_45 :
    m8b_00aab_odBoxOk 5
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_46 :
    m8b_00aab_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_47 :
    m8b_00aab_odBoxOk 5
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_48 :
    m8b_00aab_odBoxOk 5
      ⟨465, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_49 :
    m8b_00aab_odBoxOk 5
      ⟨467, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_50 :
    m8b_00aab_odBoxOk 5
      ⟨469, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_51 :
    m8b_00aab_odBoxOk 5
      ⟨471, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_52 :
    m8b_00aab_odBoxOk 5
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_53 :
    m8b_00aab_odBoxOk 5
      ⟨475, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_54 :
    m8b_00aab_odBoxOk 5
      ⟨477, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_55 :
    m8b_00aab_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_56 :
    m8b_00aab_odBoxOk 5
      ⟨485, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_57 :
    m8b_00aab_odBoxOk 5
      ⟨489, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_58 :
    m8b_00aab_odBoxOk 5
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_59 :
    m8b_00aab_odBoxOk 5
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_60 :
    m8b_00aab_odBoxOk 5
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_61 :
    m8b_00aab_odBoxOk 5
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_62 :
    m8b_00aab_odBoxOk 5
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_63 :
    m8b_00aab_odBoxOk 5
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_64 :
    m8b_00aab_odBoxOk 5
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_65 :
    m8b_00aab_odBoxOk 5
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_66 :
    m8b_00aab_odBoxOk 5
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_67 :
    m8b_00aab_odBoxOk 5
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_68 :
    m8b_00aab_odBoxOk 5
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_69 :
    m8b_00aab_odBoxOk 5
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_70 :
    m8b_00aab_odBoxOk 5
      ⟨541, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_71 :
    m8b_00aab_odBoxOk 5
      ⟨545, 553, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_72 :
    m8b_00aab_odBoxOk 5
      ⟨553, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_73 :
    m8b_00aab_odBoxOk 5
      ⟨561, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_74 :
    m8b_00aab_odBoxOk 5
      ⟨569, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_75 :
    m8b_00aab_odBoxOk 5
      ⟨577, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_76 :
    m8b_00aab_odBoxOk 5
      ⟨585, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_77 :
    m8b_00aab_odBoxOk 5
      ⟨593, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_78 :
    m8b_00aab_odBoxOk 5
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_79 :
    m8b_00aab_odBoxOk 5
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_80 :
    m8b_00aab_odBoxOk 5
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_81 :
    m8b_00aab_odBoxOk 5
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_82 :
    m8b_00aab_odBoxOk 5
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_83 :
    m8b_00aab_odBoxOk 5
      ⟨641, 649, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_84 :
    m8b_00aab_odBoxOk 5
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_85 :
    m8b_00aab_odBoxOk 5
      ⟨657, 665, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_86 :
    m8b_00aab_odBoxOk 5
      ⟨665, 673, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_87 :
    m8b_00aab_odBoxOk 5
      ⟨673, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_88 :
    m8b_00aab_odBoxOk 5
      ⟨689, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_89 :
    m8b_00aab_odBoxOk 5
      ⟨705, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_90 :
    m8b_00aab_odBoxOk 5
      ⟨721, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_91 :
    m8b_00aab_odBoxOk 5
      ⟨737, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_92 :
    m8b_00aab_odBoxOk 5
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_93 :
    m8b_00aab_odBoxOk 5
      ⟨769, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_94 :
    m8b_00aab_odBoxOk 5
      ⟨785, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_95 :
    m8b_00aab_odBoxOk 5
      ⟨801, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_96 :
    m8b_00aab_odBoxOk 5
      ⟨817, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_97 :
    m8b_00aab_odBoxOk 5
      ⟨833, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_98 :
    m8b_00aab_odBoxOk 5
      ⟨849, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_99 :
    m8b_00aab_odBoxOk 5
      ⟨865, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_100 :
    m8b_00aab_odBoxOk 5
      ⟨881, 913, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_101 :
    m8b_00aab_odBoxOk 5
      ⟨913, 945, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_102 :
    m8b_00aab_odBoxOk 5
      ⟨945, 977, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_103 :
    m8b_00aab_odBoxOk 5
      ⟨977, 1009, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_104 :
    m8b_00aab_odBoxOk 5
      ⟨1009, 1041, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_105 :
    m8b_00aab_odBoxOk 5
      ⟨1041, 1073, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_106 :
    m8b_00aab_odBoxOk 5
      ⟨1073, 1105, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_107 :
    m8b_00aab_odBoxOk 5
      ⟨1105, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_108 :
    m8b_00aab_odBoxOk 5
      ⟨1137, 1169, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_109 :
    m8b_00aab_odBoxOk 5
      ⟨1169, 1201, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_110 :
    m8b_00aab_odBoxOk 5
      ⟨1201, 1265, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_111 :
    m8b_00aab_odBoxOk 5
      ⟨1265, 1329, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_112 :
    m8b_00aab_odBoxOk 5
      ⟨1329, 1393, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_113 :
    m8b_00aab_odBoxOk 5
      ⟨1393, 1457, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_114 :
    m8b_00aab_odBoxOk 5
      ⟨1457, 1521, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_115 :
    m8b_00aab_odBoxOk 5
      ⟨1521, 1585, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_116 :
    m8b_00aab_odBoxOk 5
      ⟨1585, 1649, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_117 :
    m8b_00aab_odBoxOk 5
      ⟨1649, 1713, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_118 :
    m8b_00aab_odBoxOk 5
      ⟨1713, 1777, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_119 :
    m8b_00aab_odBoxOk 5
      ⟨1777, 1841, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_120 :
    m8b_00aab_odBoxOk 5
      ⟨1841, 1969, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_121 :
    m8b_00aab_odBoxOk 5
      ⟨1969, 2097, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_122 :
    m8b_00aab_odBoxOk 5
      ⟨2097, 2225, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_123 :
    m8b_00aab_odBoxOk 5
      ⟨2225, 2353, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_124 :
    m8b_00aab_odBoxOk 5
      ⟨2353, 2481, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_125 :
    m8b_00aab_odBoxOk 5
      ⟨2481, 2609, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_126 :
    m8b_00aab_odBoxOk 5
      ⟨2609, 2737, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_127 :
    m8b_00aab_odBoxOk 5
      ⟨2737, 2865, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_128 :
    m8b_00aab_odBoxOk 5
      ⟨2865, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_00aab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_00aab_pPos m8b_00aab_pNeg m8b_00aab_pPosCol m8b_00aab_pNegCol
      2062 2064 5120 5125 4000 5
      48 1
      501 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_00aab_pPos m8b_00aab_pNeg m8b_00aab_pPosCol m8b_00aab_pNegCol
      2062 2064 5120 5125 4000 5
      48 1
      6 1 (m8b_00aab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_59 <|
  hr
private theorem m8b_00aab_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_00aab_pPos m8b_00aab_pNeg m8b_00aab_pPosCol m8b_00aab_pNegCol
      2062 2064 5120 5125 4000 5
      48 1
      1841 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_00aab_pPos m8b_00aab_pNeg m8b_00aab_pPosCol m8b_00aab_pNegCol
      2062 2064 5120 5125 4000 5
      48 1
      501 64 (m8b_00aab_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_119 <|
  hr
private theorem m8b_00aab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_00aab_pPos m8b_00aab_pNeg m8b_00aab_pPosCol m8b_00aab_pNegCol
      2062 2064 5120 5125 4000 5
      48 1
      1841 64 m8b_00aab_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_00aab_od5_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_00aab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_00aab_pPos m8b_00aab_pNeg m8b_00aab_pPosCol m8b_00aab_pNegCol
      2062 2064 5120 5125 4000 5
      48 1
      6 1 m8b_00aab_od5_boxes = true :=
  m8b_00aab_od5_ok_s0 <|
  m8b_00aab_od5_ok_s1 <|
  m8b_00aab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
