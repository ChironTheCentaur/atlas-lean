/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP083Core

/-!
# Parent Odd Continuum Chunk 1 for `[64/125,1027/2000]x[249/200,251/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp083_od1_s0_0 :
    pcp083_odBoxOk 1
      ⟨131, 132, 64, 46, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_1 :
    pcp083_odBoxOk 1
      ⟨66, 67, 32, 46, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_2 :
    pcp083_odBoxOk 1
      ⟨67, 68, 32, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_3 :
    pcp083_odBoxOk 1
      ⟨68, 69, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_4 :
    pcp083_odBoxOk 1
      ⟨69, 71, 32, 46, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_5 :
    pcp083_odBoxOk 1
      ⟨71, 73, 32, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_6 :
    pcp083_odBoxOk 1
      ⟨73, 75, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_7 :
    pcp083_odBoxOk 1
      ⟨75, 77, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_8 :
    pcp083_odBoxOk 1
      ⟨77, 79, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_9 :
    pcp083_odBoxOk 1
      ⟨79, 81, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_10 :
    pcp083_odBoxOk 1
      ⟨81, 82, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_11 :
    pcp083_odBoxOk 1
      ⟨41, 42, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_12 :
    pcp083_odBoxOk 1
      ⟨42, 43, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_13 :
    pcp083_odBoxOk 1
      ⟨43, 44, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_14 :
    pcp083_odBoxOk 1
      ⟨44, 45, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_15 :
    pcp083_odBoxOk 1
      ⟨45, 46, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_16 :
    pcp083_odBoxOk 1
      ⟨46, 47, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_17 :
    pcp083_odBoxOk 1
      ⟨47, 48, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_18 :
    pcp083_odBoxOk 1
      ⟨48, 49, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_19 :
    pcp083_odBoxOk 1
      ⟨49, 50, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_20 :
    pcp083_odBoxOk 1
      ⟨50, 51, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_21 :
    pcp083_odBoxOk 1
      ⟨51, 52, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_22 :
    pcp083_odBoxOk 1
      ⟨26, 27, 8, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_23 :
    pcp083_odBoxOk 1
      ⟨27, 28, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_24 :
    pcp083_odBoxOk 1
      ⟨28, 29, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_25 :
    pcp083_odBoxOk 1
      ⟨29, 30, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_26 :
    pcp083_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_27 :
    pcp083_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_28 :
    pcp083_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_29 :
    pcp083_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_30 :
    pcp083_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_31 :
    pcp083_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_32 :
    pcp083_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_33 :
    pcp083_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_34 :
    pcp083_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_35 :
    pcp083_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_36 :
    pcp083_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_37 :
    pcp083_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_38 :
    pcp083_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_39 :
    pcp083_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_40 :
    pcp083_odBoxOk 1
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_41 :
    pcp083_odBoxOk 1
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_42 :
    pcp083_odBoxOk 1
      ⟨46, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_43 :
    pcp083_odBoxOk 1
      ⟨47, 48, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_44 :
    pcp083_odBoxOk 1
      ⟨48, 49, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_45 :
    pcp083_odBoxOk 1
      ⟨49, 50, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_46 :
    pcp083_odBoxOk 1
      ⟨50, 51, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_47 :
    pcp083_odBoxOk 1
      ⟨51, 52, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_48 :
    pcp083_odBoxOk 1
      ⟨52, 53, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_49 :
    pcp083_odBoxOk 1
      ⟨53, 54, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_50 :
    pcp083_odBoxOk 1
      ⟨54, 55, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_51 :
    pcp083_odBoxOk 1
      ⟨55, 56, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_52 :
    pcp083_odBoxOk 1
      ⟨56, 57, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_53 :
    pcp083_odBoxOk 1
      ⟨57, 58, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_54 :
    pcp083_odBoxOk 1
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_55 :
    pcp083_odBoxOk 1
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_56 :
    pcp083_odBoxOk 1
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_57 :
    pcp083_odBoxOk 1
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_58 :
    pcp083_odBoxOk 1
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_59 :
    pcp083_odBoxOk 1
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_60 :
    pcp083_odBoxOk 1
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_61 :
    pcp083_odBoxOk 1
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_62 :
    pcp083_odBoxOk 1
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_63 :
    pcp083_odBoxOk 1
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_64 :
    pcp083_odBoxOk 1
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_65 :
    pcp083_odBoxOk 1
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_66 :
    pcp083_odBoxOk 1
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_67 :
    pcp083_odBoxOk 1
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_68 :
    pcp083_odBoxOk 1
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_69 :
    pcp083_odBoxOk 1
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_70 :
    pcp083_odBoxOk 1
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_71 :
    pcp083_odBoxOk 1
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_72 :
    pcp083_odBoxOk 1
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_73 :
    pcp083_odBoxOk 1
      ⟨77, 78, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_74 :
    pcp083_odBoxOk 1
      ⟨78, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_75 :
    pcp083_odBoxOk 1
      ⟨79, 81, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_76 :
    pcp083_odBoxOk 1
      ⟨81, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_77 :
    pcp083_odBoxOk 1
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_78 :
    pcp083_odBoxOk 1
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_79 :
    pcp083_odBoxOk 1
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_80 :
    pcp083_odBoxOk 1
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_81 :
    pcp083_odBoxOk 1
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_82 :
    pcp083_odBoxOk 1
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_83 :
    pcp083_odBoxOk 1
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_84 :
    pcp083_odBoxOk 1
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_85 :
    pcp083_odBoxOk 1
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_86 :
    pcp083_odBoxOk 1
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_87 :
    pcp083_odBoxOk 1
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_88 :
    pcp083_odBoxOk 1
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_89 :
    pcp083_odBoxOk 1
      ⟨107, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_90 :
    pcp083_odBoxOk 1
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_91 :
    pcp083_odBoxOk 1
      ⟨115, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_92 :
    pcp083_odBoxOk 1
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_93 :
    pcp083_odBoxOk 1
      ⟨123, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_94 :
    pcp083_odBoxOk 1
      ⟨127, 131, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_95 :
    pcp083_odBoxOk 1
      ⟨131, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_96 :
    pcp083_odBoxOk 1
      ⟨135, 139, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_97 :
    pcp083_odBoxOk 1
      ⟨139, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_98 :
    pcp083_odBoxOk 1
      ⟨143, 147, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_99 :
    pcp083_odBoxOk 1
      ⟨147, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_100 :
    pcp083_odBoxOk 1
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_101 :
    pcp083_odBoxOk 1
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_102 :
    pcp083_odBoxOk 1
      ⟨159, 167, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_103 :
    pcp083_odBoxOk 1
      ⟨167, 175, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_104 :
    pcp083_odBoxOk 1
      ⟨175, 183, 8, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_105 :
    pcp083_odBoxOk 1
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_106 :
    pcp083_odBoxOk 1
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_107 :
    pcp083_odBoxOk 1
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_108 :
    pcp083_odBoxOk 1
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_109 :
    pcp083_odBoxOk 1
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_110 :
    pcp083_odBoxOk 1
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_111 :
    pcp083_odBoxOk 1
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_112 :
    pcp083_odBoxOk 1
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_113 :
    pcp083_odBoxOk 1
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_114 :
    pcp083_odBoxOk 1
      ⟨255, 271, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_115 :
    pcp083_odBoxOk 1
      ⟨271, 287, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_116 :
    pcp083_odBoxOk 1
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_117 :
    pcp083_odBoxOk 1
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_118 :
    pcp083_odBoxOk 1
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_119 :
    pcp083_odBoxOk 1
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_120 :
    pcp083_odBoxOk 1
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od1_s0_121 :
    pcp083_odBoxOk 1
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp083_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨131, 132, 64, 46, 14, 5, true⟩, ⟨66, 67, 32, 46, 14, 5, true⟩, ⟨67, 68, 32, 46, 13, 4, true⟩,
   ⟨68, 69, 32, 46, 13, 1, true⟩, ⟨69, 71, 32, 46, 15, 5, true⟩, ⟨71, 73, 32, 46, 13, 4, true⟩,
   ⟨73, 75, 32, 46, 13, 1, true⟩, ⟨75, 77, 32, 46, 12, 1, true⟩, ⟨77, 79, 32, 46, 12, 1, true⟩,
   ⟨79, 81, 32, 46, 11, 1, true⟩, ⟨81, 82, 32, 46, 10, 1, false⟩, ⟨41, 42, 16, 46, 12, 1, false⟩,
   ⟨42, 43, 16, 46, 11, 1, false⟩, ⟨43, 44, 16, 46, 10, 1, false⟩, ⟨44, 45, 16, 46, 10, 1, false⟩,
   ⟨45, 46, 16, 46, 10, 1, false⟩, ⟨46, 47, 16, 46, 10, 1, false⟩, ⟨47, 48, 16, 46, 10, 1, false⟩,
   ⟨48, 49, 16, 45, 9, 1, false⟩, ⟨49, 50, 16, 45, 9, 1, false⟩, ⟨50, 51, 16, 45, 9, 1, false⟩,
   ⟨51, 52, 16, 45, 9, 1, false⟩, ⟨26, 27, 8, 45, 11, 1, false⟩, ⟨27, 28, 8, 45, 10, 1, false⟩,
   ⟨28, 29, 8, 45, 10, 1, false⟩, ⟨29, 30, 8, 45, 10, 1, false⟩, ⟨30, 31, 8, 45, 9, 1, false⟩,
   ⟨31, 32, 8, 45, 9, 1, false⟩, ⟨32, 33, 8, 44, 9, 1, false⟩, ⟨33, 34, 8, 44, 9, 1, false⟩,
   ⟨34, 35, 8, 44, 9, 1, false⟩, ⟨35, 36, 8, 44, 9, 1, false⟩, ⟨36, 37, 8, 44, 9, 1, false⟩,
   ⟨37, 38, 8, 44, 8, 1, false⟩, ⟨38, 39, 8, 44, 8, 1, false⟩, ⟨39, 40, 8, 44, 8, 1, false⟩,
   ⟨40, 41, 8, 43, 8, 1, false⟩, ⟨41, 42, 8, 43, 8, 1, false⟩, ⟨42, 43, 8, 43, 8, 1, false⟩,
   ⟨43, 44, 8, 43, 8, 1, false⟩, ⟨44, 45, 8, 43, 8, 1, false⟩, ⟨45, 46, 8, 43, 8, 1, false⟩,
   ⟨46, 47, 8, 43, 8, 1, false⟩, ⟨47, 48, 8, 43, 8, 1, false⟩, ⟨48, 49, 8, 42, 8, 1, false⟩,
   ⟨49, 50, 8, 42, 8, 1, false⟩, ⟨50, 51, 8, 42, 8, 1, false⟩, ⟨51, 52, 8, 42, 8, 1, false⟩,
   ⟨52, 53, 8, 42, 8, 1, false⟩, ⟨53, 54, 8, 42, 8, 1, false⟩, ⟨54, 55, 8, 42, 8, 1, false⟩,
   ⟨55, 56, 8, 42, 8, 1, false⟩, ⟨56, 57, 8, 41, 8, 1, false⟩, ⟨57, 58, 8, 41, 8, 1, false⟩,
   ⟨58, 59, 8, 41, 7, 1, false⟩, ⟨59, 60, 8, 41, 7, 1, false⟩, ⟨60, 61, 8, 41, 7, 1, false⟩,
   ⟨61, 62, 8, 41, 7, 1, false⟩, ⟨62, 63, 8, 41, 7, 1, false⟩, ⟨63, 64, 8, 41, 7, 1, false⟩]
def pcp083_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨64, 65, 8, 40, 7, 1, false⟩, ⟨65, 66, 8, 40, 7, 1, false⟩, ⟨66, 67, 8, 40, 7, 1, false⟩,
   ⟨67, 68, 8, 40, 7, 1, false⟩, ⟨68, 69, 8, 40, 7, 1, false⟩, ⟨69, 70, 8, 40, 7, 1, false⟩,
   ⟨70, 71, 8, 40, 7, 1, false⟩, ⟨71, 72, 8, 40, 7, 1, false⟩, ⟨72, 73, 8, 39, 7, 1, false⟩,
   ⟨73, 74, 8, 39, 7, 1, false⟩, ⟨74, 75, 8, 39, 7, 1, false⟩, ⟨75, 76, 8, 39, 7, 1, false⟩,
   ⟨76, 77, 8, 39, 7, 1, false⟩, ⟨77, 78, 8, 39, 6, 1, false⟩, ⟨78, 79, 8, 39, 6, 1, false⟩,
   ⟨79, 81, 8, 39, 9, 1, false⟩, ⟨81, 83, 8, 38, 8, 1, false⟩, ⟨83, 85, 8, 38, 7, 1, false⟩,
   ⟨85, 87, 8, 38, 7, 1, false⟩, ⟨87, 89, 8, 38, 7, 1, false⟩, ⟨89, 91, 8, 37, 6, 1, false⟩,
   ⟨91, 93, 8, 37, 6, 1, false⟩, ⟨93, 95, 8, 37, 6, 1, false⟩, ⟨95, 97, 8, 37, 6, 1, false⟩,
   ⟨97, 99, 8, 36, 5, 1, false⟩, ⟨99, 101, 8, 36, 5, 1, false⟩, ⟨101, 103, 8, 36, 5, 1, false⟩,
   ⟨103, 105, 8, 36, 5, 1, false⟩, ⟨105, 107, 8, 35, 5, 1, false⟩, ⟨107, 111, 8, 35, 8, 1, false⟩,
   ⟨111, 115, 8, 35, 7, 1, false⟩, ⟨115, 119, 8, 34, 6, 1, false⟩, ⟨119, 123, 8, 34, 6, 1, false⟩,
   ⟨123, 127, 8, 33, 5, 1, false⟩, ⟨127, 131, 8, 33, 5, 1, false⟩, ⟨131, 135, 8, 32, 5, 1, false⟩,
   ⟨135, 139, 8, 32, 5, 1, false⟩, ⟨139, 143, 8, 31, 5, 1, false⟩, ⟨143, 147, 8, 31, 5, 1, false⟩,
   ⟨147, 151, 8, 30, 6, 0, false⟩, ⟨151, 155, 8, 30, 5, 0, false⟩, ⟨155, 159, 8, 29, 5, 0, false⟩,
   ⟨159, 167, 8, 29, 7, 1, false⟩, ⟨167, 175, 8, 28, 6, 1, false⟩, ⟨175, 183, 8, 27, 8, 0, false⟩,
   ⟨183, 191, 8, 26, 6, 0, false⟩, ⟨191, 199, 8, 25, 5, 0, false⟩, ⟨199, 207, 8, 24, 5, 0, false⟩,
   ⟨207, 215, 8, 23, 5, 0, false⟩, ⟨215, 223, 8, 22, 5, 0, false⟩, ⟨223, 231, 8, 21, 4, 0, false⟩,
   ⟨231, 239, 8, 20, 4, 0, false⟩, ⟨239, 247, 8, 19, 4, 0, false⟩, ⟨247, 255, 8, 18, 4, 0, false⟩,
   ⟨255, 271, 8, 17, 7, 1, false⟩, ⟨271, 287, 8, 15, 6, 0, false⟩, ⟨287, 303, 8, 13, 5, 0, false⟩,
   ⟨303, 319, 8, 11, 5, 0, false⟩, ⟨319, 335, 8, 9, 5, 0, false⟩, ⟨335, 351, 8, 7, 5, 0, false⟩]
def pcp083_od1_s0_boxes_c2 : List OddFastBox :=
  [⟨351, 367, 8, 5, 4, 0, false⟩, ⟨367, 384, 8, 3, 3, 0, false⟩]
def pcp083_od1_s0_boxes : List OddFastBox :=
  pcp083_od1_s0_boxes_c0 ++ pcp083_od1_s0_boxes_c1 ++ pcp083_od1_s0_boxes_c2
private theorem pcp083_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 1 48 1 384 8
      64 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 1 48 1 384 8
      131 64 (pcp083_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_59 <|
  hr
private theorem pcp083_od1_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 1 48 1 384 8
      351 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 1 48 1 384 8
      64 8 (pcp083_od1_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_119 <|
  hr
private theorem pcp083_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 1 48 1 384 8
      351 8 pcp083_od1_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od1_s0_121 <|
  checkOddSegFast_nil (by decide)
theorem pcp083_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 1 48 1 384 8
      131 64 pcp083_od1_s0_boxes = true :=
  pcp083_od1_s0_ok_s0 <|
  pcp083_od1_s0_ok_s1 <|
  pcp083_od1_s0_ok_last

theorem pcp083_od1_s0 :
    OnRect 1024 1027 2490 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp083_alpha 48 1 1
        131 64 384 8) :=
  pcp083_oddSeg 1 131 64 (by decide) 384 8 (by decide)
    pcp083_od1_s0_boxes rfl pcp083_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
