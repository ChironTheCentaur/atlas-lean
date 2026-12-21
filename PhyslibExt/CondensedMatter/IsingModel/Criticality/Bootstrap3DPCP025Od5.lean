/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP025Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp025_od5_s0_0 :
    pcp025_odBoxOk 5
      ⟨48, 49, 8, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_1 :
    pcp025_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_2 :
    pcp025_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_3 :
    pcp025_odBoxOk 5
      ⟨100, 101, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_4 :
    pcp025_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_5 :
    pcp025_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_6 :
    pcp025_odBoxOk 5
      ⟨204, 205, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_7 :
    pcp025_odBoxOk 5
      ⟨205, 206, 32, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_8 :
    pcp025_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_9 :
    pcp025_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_10 :
    pcp025_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_11 :
    pcp025_odBoxOk 5
      ⟨415, 416, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_12 :
    pcp025_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_13 :
    pcp025_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_14 :
    pcp025_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_15 :
    pcp025_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_16 :
    pcp025_odBoxOk 5
      ⟨210, 211, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_17 :
    pcp025_odBoxOk 5
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_18 :
    pcp025_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_19 :
    pcp025_odBoxOk 5
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_20 :
    pcp025_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_21 :
    pcp025_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_22 :
    pcp025_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_23 :
    pcp025_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_24 :
    pcp025_odBoxOk 5
      ⟨109, 110, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_25 :
    pcp025_odBoxOk 5
      ⟨110, 111, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_26 :
    pcp025_odBoxOk 5
      ⟨111, 112, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_27 :
    pcp025_odBoxOk 5
      ⟨112, 113, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_28 :
    pcp025_odBoxOk 5
      ⟨113, 114, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_29 :
    pcp025_odBoxOk 5
      ⟨114, 115, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_30 :
    pcp025_odBoxOk 5
      ⟨115, 116, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_31 :
    pcp025_odBoxOk 5
      ⟨116, 117, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_32 :
    pcp025_odBoxOk 5
      ⟨117, 118, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_33 :
    pcp025_odBoxOk 5
      ⟨118, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_34 :
    pcp025_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_35 :
    pcp025_odBoxOk 5
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_36 :
    pcp025_odBoxOk 5
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_37 :
    pcp025_odBoxOk 5
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_38 :
    pcp025_odBoxOk 5
      ⟨123, 124, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_39 :
    pcp025_odBoxOk 5
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_40 :
    pcp025_odBoxOk 5
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_41 :
    pcp025_odBoxOk 5
      ⟨126, 127, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_42 :
    pcp025_odBoxOk 5
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_43 :
    pcp025_odBoxOk 5
      ⟨128, 129, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_44 :
    pcp025_odBoxOk 5
      ⟨129, 130, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_45 :
    pcp025_odBoxOk 5
      ⟨130, 131, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_46 :
    pcp025_odBoxOk 5
      ⟨131, 132, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_47 :
    pcp025_odBoxOk 5
      ⟨132, 133, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_48 :
    pcp025_odBoxOk 5
      ⟨133, 134, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_49 :
    pcp025_odBoxOk 5
      ⟨134, 135, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_50 :
    pcp025_odBoxOk 5
      ⟨135, 136, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_51 :
    pcp025_odBoxOk 5
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_52 :
    pcp025_odBoxOk 5
      ⟨137, 138, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_53 :
    pcp025_odBoxOk 5
      ⟨138, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_54 :
    pcp025_odBoxOk 5
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_55 :
    pcp025_odBoxOk 5
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_56 :
    pcp025_odBoxOk 5
      ⟨141, 142, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_57 :
    pcp025_odBoxOk 5
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_58 :
    pcp025_odBoxOk 5
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_59 :
    pcp025_odBoxOk 5
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_60 :
    pcp025_odBoxOk 5
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_61 :
    pcp025_odBoxOk 5
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_62 :
    pcp025_odBoxOk 5
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_63 :
    pcp025_odBoxOk 5
      ⟨74, 75, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_64 :
    pcp025_odBoxOk 5
      ⟨75, 76, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_65 :
    pcp025_odBoxOk 5
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_66 :
    pcp025_odBoxOk 5
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_67 :
    pcp025_odBoxOk 5
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_68 :
    pcp025_odBoxOk 5
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_69 :
    pcp025_odBoxOk 5
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_70 :
    pcp025_odBoxOk 5
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_71 :
    pcp025_odBoxOk 5
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_72 :
    pcp025_odBoxOk 5
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_73 :
    pcp025_odBoxOk 5
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_74 :
    pcp025_odBoxOk 5
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_75 :
    pcp025_odBoxOk 5
      ⟨43, 44, 4, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_76 :
    pcp025_odBoxOk 5
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_77 :
    pcp025_odBoxOk 5
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_78 :
    pcp025_odBoxOk 5
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_79 :
    pcp025_odBoxOk 5
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_80 :
    pcp025_odBoxOk 5
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_81 :
    pcp025_odBoxOk 5
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_82 :
    pcp025_odBoxOk 5
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_83 :
    pcp025_odBoxOk 5
      ⟨51, 52, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_84 :
    pcp025_odBoxOk 5
      ⟨52, 53, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_85 :
    pcp025_odBoxOk 5
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_86 :
    pcp025_odBoxOk 5
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_87 :
    pcp025_odBoxOk 5
      ⟨55, 57, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_88 :
    pcp025_odBoxOk 5
      ⟨57, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_89 :
    pcp025_odBoxOk 5
      ⟨59, 61, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_90 :
    pcp025_odBoxOk 5
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_91 :
    pcp025_odBoxOk 5
      ⟨63, 65, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_92 :
    pcp025_odBoxOk 5
      ⟨65, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_93 :
    pcp025_odBoxOk 5
      ⟨67, 69, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_94 :
    pcp025_odBoxOk 5
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_95 :
    pcp025_odBoxOk 5
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_96 :
    pcp025_odBoxOk 5
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_97 :
    pcp025_odBoxOk 5
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_98 :
    pcp025_odBoxOk 5
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_99 :
    pcp025_odBoxOk 5
      ⟨79, 83, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_100 :
    pcp025_odBoxOk 5
      ⟨83, 87, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_101 :
    pcp025_odBoxOk 5
      ⟨87, 91, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_102 :
    pcp025_odBoxOk 5
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_103 :
    pcp025_odBoxOk 5
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_104 :
    pcp025_odBoxOk 5
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_105 :
    pcp025_odBoxOk 5
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_106 :
    pcp025_odBoxOk 5
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_107 :
    pcp025_odBoxOk 5
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_108 :
    pcp025_odBoxOk 5
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_109 :
    pcp025_odBoxOk 5
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_110 :
    pcp025_odBoxOk 5
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_111 :
    pcp025_odBoxOk 5
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_112 :
    pcp025_odBoxOk 5
      ⟨131, 139, 4, 16, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_113 :
    pcp025_odBoxOk 5
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_114 :
    pcp025_odBoxOk 5
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_115 :
    pcp025_odBoxOk 5
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_116 :
    pcp025_odBoxOk 5
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_117 :
    pcp025_odBoxOk 5
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_118 :
    pcp025_odBoxOk 5
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od5_s0_119 :
    pcp025_odBoxOk 5
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp025_od5_s0_boxes_c0 : List OddFastBox :=
  [⟨48, 49, 8, 42, 14, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 11, 1, true⟩,
   ⟨100, 101, 16, 42, 14, 1, true⟩, ⟨202, 203, 32, 42, 11, 1, true⟩,
   ⟨203, 204, 32, 42, 12, 1, true⟩, ⟨204, 205, 32, 42, 13, 1, true⟩,
   ⟨205, 206, 32, 42, 14, 4, true⟩, ⟨412, 413, 64, 42, 13, 1, true⟩,
   ⟨413, 414, 64, 42, 13, 1, true⟩, ⟨414, 415, 64, 42, 13, 1, true⟩,
   ⟨415, 416, 64, 42, 13, 1, true⟩, ⟨416, 417, 64, 42, 13, 1, false⟩,
   ⟨417, 418, 64, 42, 12, 1, false⟩, ⟨418, 419, 64, 42, 12, 1, false⟩,
   ⟨419, 420, 64, 42, 12, 1, false⟩, ⟨210, 211, 32, 42, 14, 1, false⟩,
   ⟨211, 212, 32, 42, 12, 1, false⟩, ⟨212, 213, 32, 42, 11, 1, false⟩,
   ⟨213, 214, 32, 42, 11, 1, false⟩, ⟨214, 215, 32, 42, 10, 1, false⟩,
   ⟨215, 216, 32, 42, 10, 1, false⟩, ⟨216, 217, 32, 42, 10, 1, false⟩,
   ⟨217, 218, 32, 42, 10, 1, false⟩, ⟨109, 110, 16, 42, 12, 1, false⟩,
   ⟨110, 111, 16, 42, 11, 1, false⟩, ⟨111, 112, 16, 42, 10, 1, false⟩,
   ⟨112, 113, 16, 41, 10, 1, false⟩, ⟨113, 114, 16, 41, 10, 1, false⟩,
   ⟨114, 115, 16, 41, 10, 1, false⟩, ⟨115, 116, 16, 41, 10, 1, false⟩,
   ⟨116, 117, 16, 41, 10, 1, false⟩, ⟨117, 118, 16, 41, 10, 1, false⟩,
   ⟨118, 119, 16, 41, 10, 1, false⟩, ⟨119, 120, 16, 41, 10, 1, false⟩,
   ⟨120, 121, 16, 41, 10, 1, false⟩, ⟨121, 122, 16, 41, 10, 1, false⟩,
   ⟨122, 123, 16, 41, 10, 1, false⟩, ⟨123, 124, 16, 41, 10, 1, false⟩,
   ⟨124, 125, 16, 41, 10, 1, false⟩, ⟨125, 126, 16, 41, 10, 1, false⟩,
   ⟨126, 127, 16, 41, 10, 1, false⟩, ⟨127, 128, 16, 41, 10, 1, false⟩,
   ⟨128, 129, 16, 40, 10, 1, false⟩, ⟨129, 130, 16, 40, 10, 1, false⟩,
   ⟨130, 131, 16, 40, 11, 1, false⟩, ⟨131, 132, 16, 40, 11, 1, false⟩,
   ⟨132, 133, 16, 40, 11, 1, false⟩, ⟨133, 134, 16, 40, 10, 1, false⟩,
   ⟨134, 135, 16, 40, 10, 1, false⟩, ⟨135, 136, 16, 40, 10, 1, false⟩,
   ⟨136, 137, 16, 40, 10, 1, false⟩, ⟨137, 138, 16, 40, 9, 1, false⟩,
   ⟨138, 139, 16, 40, 9, 1, false⟩, ⟨139, 140, 16, 40, 9, 1, false⟩,
   ⟨140, 141, 16, 40, 9, 1, false⟩, ⟨141, 142, 16, 40, 8, 1, false⟩,
   ⟨142, 143, 16, 40, 8, 1, false⟩, ⟨143, 144, 16, 40, 8, 1, false⟩,
   ⟨144, 145, 16, 39, 8, 1, false⟩]
def pcp025_od5_s0_boxes_c1 : List OddFastBox :=
  [⟨145, 146, 16, 39, 8, 1, false⟩, ⟨146, 147, 16, 39, 7, 1, false⟩,
   ⟨147, 148, 16, 39, 7, 1, false⟩, ⟨74, 75, 8, 39, 10, 1, false⟩, ⟨75, 76, 8, 39, 9, 1, false⟩,
   ⟨76, 77, 8, 39, 8, 1, false⟩, ⟨77, 78, 8, 39, 7, 1, false⟩, ⟨78, 79, 8, 39, 7, 1, false⟩,
   ⟨79, 80, 8, 39, 7, 1, false⟩, ⟨80, 81, 8, 38, 7, 1, false⟩, ⟨81, 82, 8, 38, 7, 1, false⟩,
   ⟨82, 83, 8, 38, 7, 1, false⟩, ⟨83, 84, 8, 38, 6, 1, false⟩, ⟨84, 85, 8, 38, 6, 1, false⟩,
   ⟨85, 86, 8, 38, 6, 1, false⟩, ⟨43, 44, 4, 38, 9, 1, false⟩, ⟨44, 45, 4, 37, 7, 1, false⟩,
   ⟨45, 46, 4, 37, 7, 1, false⟩, ⟨46, 47, 4, 37, 7, 1, false⟩, ⟨47, 48, 4, 37, 6, 1, false⟩,
   ⟨48, 49, 4, 36, 6, 1, false⟩, ⟨49, 50, 4, 36, 6, 1, false⟩, ⟨50, 51, 4, 36, 5, 1, false⟩,
   ⟨51, 52, 4, 36, 5, 1, false⟩, ⟨52, 53, 4, 35, 5, 1, false⟩, ⟨53, 54, 4, 35, 5, 1, false⟩,
   ⟨54, 55, 4, 35, 5, 1, false⟩, ⟨55, 57, 4, 35, 8, 1, false⟩, ⟨57, 59, 4, 34, 7, 1, false⟩,
   ⟨59, 61, 4, 34, 6, 1, false⟩, ⟨61, 63, 4, 33, 6, 1, false⟩, ⟨63, 65, 4, 33, 5, 1, false⟩,
   ⟨65, 67, 4, 32, 5, 1, false⟩, ⟨67, 69, 4, 32, 5, 1, false⟩, ⟨69, 71, 4, 31, 5, 1, false⟩,
   ⟨71, 73, 4, 31, 5, 1, false⟩, ⟨73, 75, 4, 30, 5, 1, false⟩, ⟨75, 77, 4, 30, 6, 0, false⟩,
   ⟨77, 79, 4, 29, 5, 0, false⟩, ⟨79, 83, 4, 29, 8, 1, false⟩, ⟨83, 87, 4, 28, 6, 1, false⟩,
   ⟨87, 91, 4, 27, 6, 1, false⟩, ⟨91, 95, 4, 26, 6, 0, false⟩, ⟨95, 99, 4, 25, 5, 0, false⟩,
   ⟨99, 103, 4, 24, 5, 0, false⟩, ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 4, 0, false⟩, ⟨115, 119, 4, 20, 4, 0, false⟩, ⟨119, 123, 4, 19, 4, 0, false⟩,
   ⟨123, 127, 4, 18, 4, 0, false⟩, ⟨127, 131, 4, 17, 4, 0, false⟩,
   ⟨131, 139, 4, 16, 10, 0, false⟩, ⟨139, 147, 4, 14, 6, 0, false⟩,
   ⟨147, 155, 4, 12, 5, 0, false⟩, ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩,
   ⟨171, 179, 4, 6, 4, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
def pcp025_od5_s0_boxes : List OddFastBox :=
  pcp025_od5_s0_boxes_c0 ++ pcp025_od5_s0_boxes_c1
private theorem pcp025_od5_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 5 48 1 384 8
      145 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 5 48 1 384 8
      48 8 (pcp025_od5_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_59 <|
  hr
private theorem pcp025_od5_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 5 48 1 384 8
      145 16 pcp025_od5_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od5_s0_119 <|
  checkOddSegFast_nil (by decide)
theorem pcp025_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 5 48 1 384 8
      48 8 pcp025_od5_s0_boxes = true :=
  pcp025_od5_s0_ok_s0 <|
  pcp025_od5_s0_ok_last

theorem pcp025_od5_s0 :
    OnRect 1027 1030 2440 2460 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp025_alpha 48 1 5
        48 8 384 8) :=
  pcp025_oddSeg 5 48 8 (by decide) 384 8 (by decide)
    pcp025_od5_s0_boxes rfl pcp025_od5_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
