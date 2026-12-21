/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od1_s0_0 :
    pcp000_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_1 :
    pcp000_odBoxOk 1
      ⟨33, 34, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_2 :
    pcp000_odBoxOk 1
      ⟨34, 35, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_3 :
    pcp000_odBoxOk 1
      ⟨35, 37, 16, 46, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_4 :
    pcp000_odBoxOk 1
      ⟨37, 39, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_5 :
    pcp000_odBoxOk 1
      ⟨39, 41, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_6 :
    pcp000_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_7 :
    pcp000_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_8 :
    pcp000_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_9 :
    pcp000_odBoxOk 1
      ⟨44, 45, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_10 :
    pcp000_odBoxOk 1
      ⟨45, 47, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_11 :
    pcp000_odBoxOk 1
      ⟨47, 49, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_12 :
    pcp000_odBoxOk 1
      ⟨49, 51, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_13 :
    pcp000_odBoxOk 1
      ⟨51, 53, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_14 :
    pcp000_odBoxOk 1
      ⟨53, 55, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_15 :
    pcp000_odBoxOk 1
      ⟨55, 57, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_16 :
    pcp000_odBoxOk 1
      ⟨57, 59, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_17 :
    pcp000_odBoxOk 1
      ⟨59, 61, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_18 :
    pcp000_odBoxOk 1
      ⟨61, 63, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_19 :
    pcp000_odBoxOk 1
      ⟨63, 65, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_20 :
    pcp000_odBoxOk 1
      ⟨65, 67, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_21 :
    pcp000_odBoxOk 1
      ⟨67, 69, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_22 :
    pcp000_odBoxOk 1
      ⟨69, 71, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_23 :
    pcp000_odBoxOk 1
      ⟨71, 73, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_24 :
    pcp000_odBoxOk 1
      ⟨73, 75, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_25 :
    pcp000_odBoxOk 1
      ⟨75, 77, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_26 :
    pcp000_odBoxOk 1
      ⟨77, 79, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_27 :
    pcp000_odBoxOk 1
      ⟨79, 81, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_28 :
    pcp000_odBoxOk 1
      ⟨81, 83, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_29 :
    pcp000_odBoxOk 1
      ⟨83, 85, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_30 :
    pcp000_odBoxOk 1
      ⟨85, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_31 :
    pcp000_odBoxOk 1
      ⟨89, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_32 :
    pcp000_odBoxOk 1
      ⟨93, 97, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_33 :
    pcp000_odBoxOk 1
      ⟨97, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_34 :
    pcp000_odBoxOk 1
      ⟨101, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_35 :
    pcp000_odBoxOk 1
      ⟨105, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_36 :
    pcp000_odBoxOk 1
      ⟨109, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_37 :
    pcp000_odBoxOk 1
      ⟨113, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_38 :
    pcp000_odBoxOk 1
      ⟨117, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_39 :
    pcp000_odBoxOk 1
      ⟨121, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_40 :
    pcp000_odBoxOk 1
      ⟨125, 129, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_41 :
    pcp000_odBoxOk 1
      ⟨129, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_42 :
    pcp000_odBoxOk 1
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_43 :
    pcp000_odBoxOk 1
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_44 :
    pcp000_odBoxOk 1
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_45 :
    pcp000_odBoxOk 1
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_46 :
    pcp000_odBoxOk 1
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_47 :
    pcp000_odBoxOk 1
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_48 :
    pcp000_odBoxOk 1
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_49 :
    pcp000_odBoxOk 1
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_50 :
    pcp000_odBoxOk 1
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_51 :
    pcp000_odBoxOk 1
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_52 :
    pcp000_odBoxOk 1
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_53 :
    pcp000_odBoxOk 1
      ⟨155, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_54 :
    pcp000_odBoxOk 1
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_55 :
    pcp000_odBoxOk 1
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_56 :
    pcp000_odBoxOk 1
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_57 :
    pcp000_odBoxOk 1
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_58 :
    pcp000_odBoxOk 1
      ⟨161, 162, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_59 :
    pcp000_odBoxOk 1
      ⟨162, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_60 :
    pcp000_odBoxOk 1
      ⟨163, 164, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_61 :
    pcp000_odBoxOk 1
      ⟨164, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_62 :
    pcp000_odBoxOk 1
      ⟨165, 166, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_63 :
    pcp000_odBoxOk 1
      ⟨166, 167, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_64 :
    pcp000_odBoxOk 1
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_65 :
    pcp000_odBoxOk 1
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_66 :
    pcp000_odBoxOk 1
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_67 :
    pcp000_odBoxOk 1
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_68 :
    pcp000_odBoxOk 1
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_69 :
    pcp000_odBoxOk 1
      ⟨86, 87, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_70 :
    pcp000_odBoxOk 1
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_71 :
    pcp000_odBoxOk 1
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_72 :
    pcp000_odBoxOk 1
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_73 :
    pcp000_odBoxOk 1
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_74 :
    pcp000_odBoxOk 1
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_75 :
    pcp000_odBoxOk 1
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_76 :
    pcp000_odBoxOk 1
      ⟨93, 95, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_77 :
    pcp000_odBoxOk 1
      ⟨95, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_78 :
    pcp000_odBoxOk 1
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_79 :
    pcp000_odBoxOk 1
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_80 :
    pcp000_odBoxOk 1
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_81 :
    pcp000_odBoxOk 1
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_82 :
    pcp000_odBoxOk 1
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_83 :
    pcp000_odBoxOk 1
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_84 :
    pcp000_odBoxOk 1
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_85 :
    pcp000_odBoxOk 1
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_86 :
    pcp000_odBoxOk 1
      ⟨115, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_87 :
    pcp000_odBoxOk 1
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_88 :
    pcp000_odBoxOk 1
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_89 :
    pcp000_odBoxOk 1
      ⟨127, 131, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_90 :
    pcp000_odBoxOk 1
      ⟨131, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_91 :
    pcp000_odBoxOk 1
      ⟨135, 139, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_92 :
    pcp000_odBoxOk 1
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_93 :
    pcp000_odBoxOk 1
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_94 :
    pcp000_odBoxOk 1
      ⟨147, 155, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_95 :
    pcp000_odBoxOk 1
      ⟨155, 163, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_96 :
    pcp000_odBoxOk 1
      ⟨163, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_97 :
    pcp000_odBoxOk 1
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_98 :
    pcp000_odBoxOk 1
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_99 :
    pcp000_odBoxOk 1
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_100 :
    pcp000_odBoxOk 1
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_101 :
    pcp000_odBoxOk 1
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_102 :
    pcp000_odBoxOk 1
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_103 :
    pcp000_odBoxOk 1
      ⟨219, 227, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_104 :
    pcp000_odBoxOk 1
      ⟨227, 243, 8, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_105 :
    pcp000_odBoxOk 1
      ⟨243, 259, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_106 :
    pcp000_odBoxOk 1
      ⟨259, 275, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_107 :
    pcp000_odBoxOk 1
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_108 :
    pcp000_odBoxOk 1
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_109 :
    pcp000_odBoxOk 1
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_110 :
    pcp000_odBoxOk 1
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_111 :
    pcp000_odBoxOk 1
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od1_s0_112 :
    pcp000_odBoxOk 1
      ⟨355, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp000_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨32, 33, 16, 46, 12, 1, true⟩, ⟨33, 34, 16, 46, 10, 1, true⟩, ⟨34, 35, 16, 46, 10, 1, true⟩,
   ⟨35, 37, 16, 46, 11, 4, true⟩, ⟨37, 39, 16, 46, 11, 1, true⟩, ⟨39, 41, 16, 46, 10, 1, true⟩,
   ⟨41, 42, 16, 46, 8, 1, false⟩, ⟨42, 43, 16, 46, 8, 1, false⟩, ⟨43, 44, 16, 46, 8, 1, false⟩,
   ⟨44, 45, 16, 46, 8, 1, false⟩, ⟨45, 47, 16, 46, 10, 1, false⟩, ⟨47, 49, 16, 46, 9, 1, false⟩,
   ⟨49, 51, 16, 45, 9, 1, false⟩, ⟨51, 53, 16, 45, 9, 1, false⟩, ⟨53, 55, 16, 45, 8, 1, false⟩,
   ⟨55, 57, 16, 45, 8, 1, false⟩, ⟨57, 59, 16, 45, 8, 1, false⟩, ⟨59, 61, 16, 45, 8, 1, false⟩,
   ⟨61, 63, 16, 45, 8, 1, false⟩, ⟨63, 65, 16, 45, 8, 1, false⟩, ⟨65, 67, 16, 44, 8, 1, false⟩,
   ⟨67, 69, 16, 44, 8, 1, false⟩, ⟨69, 71, 16, 44, 8, 1, false⟩, ⟨71, 73, 16, 44, 8, 1, false⟩,
   ⟨73, 75, 16, 44, 8, 1, false⟩, ⟨75, 77, 16, 44, 7, 1, false⟩, ⟨77, 79, 16, 44, 7, 1, false⟩,
   ⟨79, 81, 16, 44, 7, 1, false⟩, ⟨81, 83, 16, 43, 7, 1, false⟩, ⟨83, 85, 16, 43, 7, 1, false⟩,
   ⟨85, 89, 16, 43, 10, 1, false⟩, ⟨89, 93, 16, 43, 9, 1, false⟩, ⟨93, 97, 16, 43, 9, 1, false⟩,
   ⟨97, 101, 16, 42, 9, 1, false⟩, ⟨101, 105, 16, 42, 8, 1, false⟩,
   ⟨105, 109, 16, 42, 8, 1, false⟩, ⟨109, 113, 16, 42, 8, 1, false⟩,
   ⟨113, 117, 16, 41, 8, 1, false⟩, ⟨117, 121, 16, 41, 8, 1, false⟩,
   ⟨121, 125, 16, 41, 8, 1, false⟩, ⟨125, 129, 16, 41, 9, 1, false⟩,
   ⟨129, 133, 16, 40, 9, 1, false⟩, ⟨133, 135, 16, 40, 7, 1, false⟩,
   ⟨135, 137, 16, 40, 7, 1, false⟩, ⟨137, 139, 16, 40, 7, 1, false⟩,
   ⟨139, 141, 16, 40, 7, 1, false⟩, ⟨141, 143, 16, 40, 7, 1, false⟩,
   ⟨143, 145, 16, 40, 7, 1, false⟩, ⟨145, 147, 16, 39, 7, 1, false⟩,
   ⟨147, 149, 16, 39, 8, 1, false⟩, ⟨149, 151, 16, 39, 8, 1, false⟩,
   ⟨151, 153, 16, 39, 8, 1, false⟩, ⟨153, 155, 16, 39, 9, 1, false⟩,
   ⟨155, 157, 16, 39, 10, 1, false⟩, ⟨157, 158, 16, 39, 8, 1, false⟩,
   ⟨158, 159, 16, 39, 8, 1, false⟩, ⟨159, 160, 16, 39, 8, 1, false⟩,
   ⟨160, 161, 16, 38, 8, 1, false⟩, ⟨161, 162, 16, 38, 9, 1, false⟩,
   ⟨162, 163, 16, 38, 9, 1, false⟩]
def pcp000_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨163, 164, 16, 38, 9, 1, false⟩, ⟨164, 165, 16, 38, 9, 1, false⟩,
   ⟨165, 166, 16, 38, 9, 1, false⟩, ⟨166, 167, 16, 38, 9, 1, false⟩,
   ⟨167, 168, 16, 38, 9, 1, false⟩, ⟨168, 169, 16, 38, 8, 1, false⟩,
   ⟨169, 170, 16, 38, 8, 1, false⟩, ⟨170, 171, 16, 38, 8, 1, false⟩,
   ⟨171, 172, 16, 38, 8, 1, false⟩, ⟨86, 87, 8, 38, 10, 1, false⟩, ⟨87, 88, 8, 38, 8, 1, false⟩,
   ⟨88, 89, 8, 37, 8, 1, false⟩, ⟨89, 90, 8, 37, 7, 1, false⟩, ⟨90, 91, 8, 37, 7, 1, false⟩,
   ⟨91, 92, 8, 37, 7, 1, false⟩, ⟨92, 93, 8, 37, 7, 1, false⟩, ⟨93, 95, 8, 37, 10, 1, false⟩,
   ⟨95, 97, 8, 37, 8, 1, false⟩, ⟨97, 99, 8, 36, 7, 1, false⟩, ⟨99, 101, 8, 36, 7, 1, false⟩,
   ⟨101, 103, 8, 36, 6, 1, false⟩, ⟨103, 105, 8, 36, 6, 1, false⟩, ⟨105, 107, 8, 35, 6, 1, false⟩,
   ⟨107, 109, 8, 35, 5, 1, false⟩, ⟨109, 111, 8, 35, 5, 1, false⟩, ⟨111, 115, 8, 35, 7, 1, false⟩,
   ⟨115, 119, 8, 34, 7, 1, false⟩, ⟨119, 123, 8, 34, 6, 1, false⟩, ⟨123, 127, 8, 33, 6, 1, false⟩,
   ⟨127, 131, 8, 33, 5, 1, false⟩, ⟨131, 135, 8, 32, 5, 1, false⟩, ⟨135, 139, 8, 32, 7, 0, false⟩,
   ⟨139, 143, 8, 31, 6, 0, false⟩, ⟨143, 147, 8, 31, 5, 0, false⟩, ⟨147, 155, 8, 30, 8, 1, false⟩,
   ⟨155, 163, 8, 29, 6, 1, false⟩, ⟨163, 171, 8, 28, 6, 0, false⟩, ⟨171, 179, 8, 27, 6, 0, false⟩,
   ⟨179, 187, 8, 26, 5, 0, false⟩, ⟨187, 195, 8, 25, 5, 0, false⟩, ⟨195, 203, 8, 24, 5, 0, false⟩,
   ⟨203, 211, 8, 23, 5, 0, false⟩, ⟨211, 219, 8, 22, 4, 0, false⟩, ⟨219, 227, 8, 21, 4, 0, false⟩,
   ⟨227, 243, 8, 20, 8, 0, false⟩, ⟨243, 259, 8, 18, 6, 0, false⟩, ⟨259, 275, 8, 16, 6, 0, false⟩,
   ⟨275, 291, 8, 14, 5, 0, false⟩, ⟨291, 307, 8, 12, 5, 0, false⟩, ⟨307, 323, 8, 10, 5, 0, false⟩,
   ⟨323, 339, 8, 8, 5, 0, false⟩, ⟨339, 355, 8, 6, 4, 0, false⟩, ⟨355, 384, 8, 4, 4, 0, false⟩]
def pcp000_od1_s0_boxes : List OddFastBox :=
  pcp000_od1_s0_boxes_c0 ++ pcp000_od1_s0_boxes_c1
private theorem pcp000_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 1 48 1 384 8
      163 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 1 48 1 384 8
      32 16 (pcp000_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_59 <|
  hr
private theorem pcp000_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 1 48 1 384 8
      163 16 pcp000_od1_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od1_s0_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp000_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 1 48 1 384 8
      32 16 pcp000_od1_s0_boxes = true :=
  pcp000_od1_s0_ok_s0 <|
  pcp000_od1_s0_ok_last

theorem pcp000_od1_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 1
        32 16 384 8) :=
  pcp000_oddSeg 1 32 16 (by decide) 384 8 (by decide)
    pcp000_od1_s0_boxes rfl pcp000_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
