/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP106Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,1031/2000]x[2793/2000,1397/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp106_od1_s0_0 :
    pcp106_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_1 :
    pcp106_odBoxOk 1
      ⟨33, 34, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_2 :
    pcp106_odBoxOk 1
      ⟨34, 35, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_3 :
    pcp106_odBoxOk 1
      ⟨35, 36, 16, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_4 :
    pcp106_odBoxOk 1
      ⟨18, 19, 8, 46, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_5 :
    pcp106_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_6 :
    pcp106_odBoxOk 1
      ⟨40, 41, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_7 :
    pcp106_odBoxOk 1
      ⟨41, 42, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_8 :
    pcp106_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_9 :
    pcp106_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_10 :
    pcp106_odBoxOk 1
      ⟨44, 45, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_11 :
    pcp106_odBoxOk 1
      ⟨45, 47, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_12 :
    pcp106_odBoxOk 1
      ⟨47, 49, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_13 :
    pcp106_odBoxOk 1
      ⟨49, 51, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_14 :
    pcp106_odBoxOk 1
      ⟨51, 53, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_15 :
    pcp106_odBoxOk 1
      ⟨53, 55, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_16 :
    pcp106_odBoxOk 1
      ⟨55, 57, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_17 :
    pcp106_odBoxOk 1
      ⟨57, 59, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_18 :
    pcp106_odBoxOk 1
      ⟨59, 61, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_19 :
    pcp106_odBoxOk 1
      ⟨61, 63, 16, 45, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_20 :
    pcp106_odBoxOk 1
      ⟨63, 65, 16, 45, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_21 :
    pcp106_odBoxOk 1
      ⟨65, 67, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_22 :
    pcp106_odBoxOk 1
      ⟨67, 71, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_23 :
    pcp106_odBoxOk 1
      ⟨71, 75, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_24 :
    pcp106_odBoxOk 1
      ⟨75, 79, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_25 :
    pcp106_odBoxOk 1
      ⟨79, 83, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_26 :
    pcp106_odBoxOk 1
      ⟨83, 87, 16, 43, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_27 :
    pcp106_odBoxOk 1
      ⟨87, 91, 16, 43, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_28 :
    pcp106_odBoxOk 1
      ⟨91, 95, 16, 43, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_29 :
    pcp106_odBoxOk 1
      ⟨95, 99, 16, 43, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_30 :
    pcp106_odBoxOk 1
      ⟨99, 103, 16, 42, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_31 :
    pcp106_odBoxOk 1
      ⟨103, 107, 16, 42, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_32 :
    pcp106_odBoxOk 1
      ⟨107, 111, 16, 42, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_33 :
    pcp106_odBoxOk 1
      ⟨111, 115, 16, 42, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_34 :
    pcp106_odBoxOk 1
      ⟨115, 119, 16, 41, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_35 :
    pcp106_odBoxOk 1
      ⟨119, 123, 16, 41, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_36 :
    pcp106_odBoxOk 1
      ⟨123, 127, 16, 41, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_37 :
    pcp106_odBoxOk 1
      ⟨127, 131, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_38 :
    pcp106_odBoxOk 1
      ⟨131, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_39 :
    pcp106_odBoxOk 1
      ⟨135, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_40 :
    pcp106_odBoxOk 1
      ⟨139, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_41 :
    pcp106_odBoxOk 1
      ⟨143, 147, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_42 :
    pcp106_odBoxOk 1
      ⟨147, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_43 :
    pcp106_odBoxOk 1
      ⟨151, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_44 :
    pcp106_odBoxOk 1
      ⟨155, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_45 :
    pcp106_odBoxOk 1
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_46 :
    pcp106_odBoxOk 1
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_47 :
    pcp106_odBoxOk 1
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_48 :
    pcp106_odBoxOk 1
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_49 :
    pcp106_odBoxOk 1
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_50 :
    pcp106_odBoxOk 1
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_51 :
    pcp106_odBoxOk 1
      ⟨171, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_52 :
    pcp106_odBoxOk 1
      ⟨173, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_53 :
    pcp106_odBoxOk 1
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_54 :
    pcp106_odBoxOk 1
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_55 :
    pcp106_odBoxOk 1
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_56 :
    pcp106_odBoxOk 1
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_57 :
    pcp106_odBoxOk 1
      ⟨183, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_58 :
    pcp106_odBoxOk 1
      ⟨185, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_59 :
    pcp106_odBoxOk 1
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_60 :
    pcp106_odBoxOk 1
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_61 :
    pcp106_odBoxOk 1
      ⟨191, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_62 :
    pcp106_odBoxOk 1
      ⟨193, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_63 :
    pcp106_odBoxOk 1
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_64 :
    pcp106_odBoxOk 1
      ⟨197, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_65 :
    pcp106_odBoxOk 1
      ⟨199, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_66 :
    pcp106_odBoxOk 1
      ⟨201, 205, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_67 :
    pcp106_odBoxOk 1
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_68 :
    pcp106_odBoxOk 1
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_69 :
    pcp106_odBoxOk 1
      ⟨213, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_70 :
    pcp106_odBoxOk 1
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_71 :
    pcp106_odBoxOk 1
      ⟨221, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_72 :
    pcp106_odBoxOk 1
      ⟨225, 229, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_73 :
    pcp106_odBoxOk 1
      ⟨229, 233, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_74 :
    pcp106_odBoxOk 1
      ⟨233, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_75 :
    pcp106_odBoxOk 1
      ⟨237, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_76 :
    pcp106_odBoxOk 1
      ⟨241, 249, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_77 :
    pcp106_odBoxOk 1
      ⟨249, 257, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_78 :
    pcp106_odBoxOk 1
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_79 :
    pcp106_odBoxOk 1
      ⟨265, 273, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_80 :
    pcp106_odBoxOk 1
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_81 :
    pcp106_odBoxOk 1
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_82 :
    pcp106_odBoxOk 1
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_83 :
    pcp106_odBoxOk 1
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_84 :
    pcp106_odBoxOk 1
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_85 :
    pcp106_odBoxOk 1
      ⟨313, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_86 :
    pcp106_odBoxOk 1
      ⟨321, 329, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_87 :
    pcp106_odBoxOk 1
      ⟨329, 337, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_88 :
    pcp106_odBoxOk 1
      ⟨337, 353, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_89 :
    pcp106_odBoxOk 1
      ⟨353, 369, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_90 :
    pcp106_odBoxOk 1
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_91 :
    pcp106_odBoxOk 1
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_92 :
    pcp106_odBoxOk 1
      ⟨401, 417, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_93 :
    pcp106_odBoxOk 1
      ⟨417, 433, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_94 :
    pcp106_odBoxOk 1
      ⟨433, 449, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_95 :
    pcp106_odBoxOk 1
      ⟨449, 465, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_96 :
    pcp106_odBoxOk 1
      ⟨465, 481, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_97 :
    pcp106_odBoxOk 1
      ⟨481, 497, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_98 :
    pcp106_odBoxOk 1
      ⟨497, 513, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_99 :
    pcp106_odBoxOk 1
      ⟨513, 529, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_100 :
    pcp106_odBoxOk 1
      ⟨529, 545, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_101 :
    pcp106_odBoxOk 1
      ⟨545, 561, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_102 :
    pcp106_odBoxOk 1
      ⟨561, 593, 16, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_103 :
    pcp106_odBoxOk 1
      ⟨593, 625, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_104 :
    pcp106_odBoxOk 1
      ⟨625, 657, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_105 :
    pcp106_odBoxOk 1
      ⟨657, 689, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_106 :
    pcp106_odBoxOk 1
      ⟨689, 721, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_107 :
    pcp106_odBoxOk 1
      ⟨1442, 1489, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od1_s0_108 :
    pcp106_odBoxOk 1
      ⟨1489, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨32, 33, 16, 46, 12, 1, true⟩, ⟨33, 34, 16, 46, 10, 1, true⟩, ⟨34, 35, 16, 46, 10, 1, true⟩,
   ⟨35, 36, 16, 46, 9, 1, true⟩, ⟨18, 19, 8, 46, 12, 4, true⟩, ⟨19, 20, 8, 46, 11, 1, true⟩,
   ⟨40, 41, 16, 46, 9, 1, false⟩, ⟨41, 42, 16, 46, 9, 1, false⟩, ⟨42, 43, 16, 46, 8, 1, false⟩,
   ⟨43, 44, 16, 46, 8, 1, false⟩, ⟨44, 45, 16, 46, 8, 1, false⟩, ⟨45, 47, 16, 46, 11, 1, false⟩,
   ⟨47, 49, 16, 46, 9, 1, false⟩, ⟨49, 51, 16, 45, 9, 1, false⟩, ⟨51, 53, 16, 45, 8, 1, false⟩,
   ⟨53, 55, 16, 45, 8, 1, false⟩, ⟨55, 57, 16, 45, 8, 1, false⟩, ⟨57, 59, 16, 45, 8, 1, false⟩,
   ⟨59, 61, 16, 45, 8, 1, false⟩, ⟨61, 63, 16, 45, 7, 1, false⟩, ⟨63, 65, 16, 45, 7, 1, false⟩,
   ⟨65, 67, 16, 44, 7, 1, false⟩, ⟨67, 71, 16, 44, 9, 1, false⟩, ⟨71, 75, 16, 44, 8, 1, false⟩,
   ⟨75, 79, 16, 44, 8, 1, false⟩, ⟨79, 83, 16, 44, 7, 1, false⟩, ⟨83, 87, 16, 43, 9, 0, false⟩,
   ⟨87, 91, 16, 43, 8, 0, false⟩, ⟨91, 95, 16, 43, 8, 0, false⟩, ⟨95, 99, 16, 43, 8, 0, false⟩,
   ⟨99, 103, 16, 42, 7, 0, false⟩, ⟨103, 107, 16, 42, 7, 0, false⟩,
   ⟨107, 111, 16, 42, 7, 0, false⟩, ⟨111, 115, 16, 42, 7, 0, false⟩,
   ⟨115, 119, 16, 41, 7, 0, false⟩, ⟨119, 123, 16, 41, 8, 0, false⟩,
   ⟨123, 127, 16, 41, 8, 0, false⟩, ⟨127, 131, 16, 41, 6, 1, false⟩,
   ⟨131, 135, 16, 40, 7, 1, false⟩, ⟨135, 139, 16, 40, 7, 1, false⟩,
   ⟨139, 143, 16, 40, 7, 1, false⟩, ⟨143, 147, 16, 40, 7, 1, false⟩,
   ⟨147, 151, 16, 39, 7, 1, false⟩, ⟨151, 155, 16, 39, 8, 1, false⟩,
   ⟨155, 159, 16, 39, 10, 1, false⟩, ⟨159, 161, 16, 39, 7, 1, false⟩,
   ⟨161, 163, 16, 38, 7, 1, false⟩, ⟨163, 165, 16, 38, 7, 1, false⟩,
   ⟨165, 167, 16, 38, 7, 1, false⟩, ⟨167, 169, 16, 38, 7, 1, false⟩,
   ⟨169, 171, 16, 38, 7, 1, false⟩, ⟨171, 173, 16, 38, 8, 1, false⟩,
   ⟨173, 175, 16, 38, 8, 1, false⟩, ⟨175, 177, 16, 38, 8, 1, false⟩,
   ⟨177, 179, 16, 37, 8, 1, false⟩, ⟨179, 181, 16, 37, 9, 1, false⟩,
   ⟨181, 183, 16, 37, 8, 1, false⟩, ⟨183, 185, 16, 37, 8, 1, false⟩,
   ⟨185, 187, 16, 37, 8, 1, false⟩, ⟨187, 189, 16, 37, 7, 1, false⟩]
def pcp106_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨189, 191, 16, 37, 7, 1, false⟩, ⟨191, 193, 16, 37, 7, 1, false⟩,
   ⟨193, 195, 16, 36, 7, 1, false⟩, ⟨195, 197, 16, 36, 6, 1, false⟩,
   ⟨197, 199, 16, 36, 6, 1, false⟩, ⟨199, 201, 16, 36, 6, 1, false⟩,
   ⟨201, 205, 16, 36, 8, 1, false⟩, ⟨205, 209, 16, 36, 7, 1, false⟩,
   ⟨209, 213, 16, 35, 7, 1, false⟩, ⟨213, 217, 16, 35, 6, 1, false⟩,
   ⟨217, 221, 16, 35, 6, 1, false⟩, ⟨221, 225, 16, 35, 5, 1, false⟩,
   ⟨225, 229, 16, 34, 7, 0, false⟩, ⟨229, 233, 16, 34, 6, 0, false⟩,
   ⟨233, 237, 16, 34, 5, 0, false⟩, ⟨237, 241, 16, 34, 5, 0, false⟩,
   ⟨241, 249, 16, 33, 7, 1, false⟩, ⟨249, 257, 16, 33, 7, 0, false⟩,
   ⟨257, 265, 16, 32, 6, 0, false⟩, ⟨265, 273, 16, 32, 6, 0, false⟩,
   ⟨273, 281, 16, 31, 5, 0, false⟩, ⟨281, 289, 16, 31, 5, 0, false⟩,
   ⟨289, 297, 16, 30, 5, 0, false⟩, ⟨297, 305, 16, 30, 5, 0, false⟩,
   ⟨305, 313, 16, 29, 5, 0, false⟩, ⟨313, 321, 16, 29, 5, 0, false⟩,
   ⟨321, 329, 16, 28, 4, 0, false⟩, ⟨329, 337, 16, 28, 4, 0, false⟩,
   ⟨337, 353, 16, 27, 7, 0, false⟩, ⟨353, 369, 16, 26, 6, 0, false⟩,
   ⟨369, 385, 16, 25, 5, 0, false⟩, ⟨385, 401, 16, 24, 5, 0, false⟩,
   ⟨401, 417, 16, 23, 5, 0, false⟩, ⟨417, 433, 16, 22, 5, 0, false⟩,
   ⟨433, 449, 16, 21, 5, 0, false⟩, ⟨449, 465, 16, 20, 5, 0, false⟩,
   ⟨465, 481, 16, 19, 5, 0, false⟩, ⟨481, 497, 16, 18, 4, 0, false⟩,
   ⟨497, 513, 16, 17, 4, 0, false⟩, ⟨513, 529, 16, 16, 4, 0, false⟩,
   ⟨529, 545, 16, 15, 4, 0, false⟩, ⟨545, 561, 16, 14, 4, 0, false⟩,
   ⟨561, 593, 16, 13, 7, 0, false⟩, ⟨593, 625, 16, 11, 6, 0, false⟩,
   ⟨625, 657, 16, 9, 6, 0, false⟩, ⟨657, 689, 16, 7, 5, 0, false⟩, ⟨689, 721, 16, 5, 5, 0, false⟩,
   ⟨1442, 1489, 32, 3, 3, 0, false⟩, ⟨1489, 1536, 32, 2, 2, 0, false⟩]
def pcp106_od1_s0_boxes : List OddFastBox :=
  pcp106_od1_s0_boxes_c0 ++ pcp106_od1_s0_boxes_c1
private theorem pcp106_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 1 48 1 1536 32
      189 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 1 48 1 1536 32
      32 16 (pcp106_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_59 <|
  hr
private theorem pcp106_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 1 48 1 1536 32
      189 16 pcp106_od1_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od1_s0_108 <|
  checkOddSegFast_nil (by decide)
theorem pcp106_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 1 48 1 1536 32
      32 16 pcp106_od1_s0_boxes = true :=
  pcp106_od1_s0_ok_s0 <|
  pcp106_od1_s0_ok_last

theorem pcp106_od1_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 1
        32 16 1536 32) :=
  pcp106_oddSeg 1 32 16 (by decide) 1536 32 (by decide)
    pcp106_od1_s0_boxes rfl pcp106_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
