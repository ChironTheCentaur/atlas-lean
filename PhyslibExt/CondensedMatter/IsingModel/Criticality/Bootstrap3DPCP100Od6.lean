/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Odd Continuum Chunk 6 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_od6_s0_0 :
    pcp100_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_1 :
    pcp100_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_2 :
    pcp100_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_3 :
    pcp100_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_4 :
    pcp100_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_5 :
    pcp100_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_6 :
    pcp100_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_7 :
    pcp100_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_8 :
    pcp100_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_9 :
    pcp100_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_10 :
    pcp100_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_11 :
    pcp100_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_12 :
    pcp100_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_13 :
    pcp100_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_14 :
    pcp100_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_15 :
    pcp100_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_16 :
    pcp100_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_17 :
    pcp100_odBoxOk 6
      ⟨123, 124, 16, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_18 :
    pcp100_odBoxOk 6
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_19 :
    pcp100_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_20 :
    pcp100_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_21 :
    pcp100_odBoxOk 6
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_22 :
    pcp100_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_23 :
    pcp100_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_24 :
    pcp100_odBoxOk 6
      ⟨130, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_25 :
    pcp100_odBoxOk 6
      ⟨131, 132, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_26 :
    pcp100_odBoxOk 6
      ⟨66, 67, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_27 :
    pcp100_odBoxOk 6
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_28 :
    pcp100_odBoxOk 6
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_29 :
    pcp100_odBoxOk 6
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_30 :
    pcp100_odBoxOk 6
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_31 :
    pcp100_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_32 :
    pcp100_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_33 :
    pcp100_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_34 :
    pcp100_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_35 :
    pcp100_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_36 :
    pcp100_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_37 :
    pcp100_odBoxOk 6
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_38 :
    pcp100_odBoxOk 6
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_39 :
    pcp100_odBoxOk 6
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_40 :
    pcp100_odBoxOk 6
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_41 :
    pcp100_odBoxOk 6
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_42 :
    pcp100_odBoxOk 6
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_43 :
    pcp100_odBoxOk 6
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_44 :
    pcp100_odBoxOk 6
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_45 :
    pcp100_odBoxOk 6
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_46 :
    pcp100_odBoxOk 6
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_47 :
    pcp100_odBoxOk 6
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_48 :
    pcp100_odBoxOk 6
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_49 :
    pcp100_odBoxOk 6
      ⟨89, 90, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_50 :
    pcp100_odBoxOk 6
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_51 :
    pcp100_odBoxOk 6
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_52 :
    pcp100_odBoxOk 6
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_53 :
    pcp100_odBoxOk 6
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_54 :
    pcp100_odBoxOk 6
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_55 :
    pcp100_odBoxOk 6
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_56 :
    pcp100_odBoxOk 6
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_57 :
    pcp100_odBoxOk 6
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_58 :
    pcp100_odBoxOk 6
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_59 :
    pcp100_odBoxOk 6
      ⟨99, 100, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_60 :
    pcp100_odBoxOk 6
      ⟨100, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_61 :
    pcp100_odBoxOk 6
      ⟨101, 103, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_62 :
    pcp100_odBoxOk 6
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_63 :
    pcp100_odBoxOk 6
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_64 :
    pcp100_odBoxOk 6
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_65 :
    pcp100_odBoxOk 6
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_66 :
    pcp100_odBoxOk 6
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_67 :
    pcp100_odBoxOk 6
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_68 :
    pcp100_odBoxOk 6
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_69 :
    pcp100_odBoxOk 6
      ⟨117, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_70 :
    pcp100_odBoxOk 6
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_71 :
    pcp100_odBoxOk 6
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_72 :
    pcp100_odBoxOk 6
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_73 :
    pcp100_odBoxOk 6
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_74 :
    pcp100_odBoxOk 6
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_75 :
    pcp100_odBoxOk 6
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_76 :
    pcp100_odBoxOk 6
      ⟨131, 135, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_77 :
    pcp100_odBoxOk 6
      ⟨135, 139, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_78 :
    pcp100_odBoxOk 6
      ⟨139, 143, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_79 :
    pcp100_odBoxOk 6
      ⟨143, 147, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_80 :
    pcp100_odBoxOk 6
      ⟨147, 151, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_81 :
    pcp100_odBoxOk 6
      ⟨151, 155, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_82 :
    pcp100_odBoxOk 6
      ⟨155, 159, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_83 :
    pcp100_odBoxOk 6
      ⟨159, 163, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_84 :
    pcp100_odBoxOk 6
      ⟨163, 167, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_85 :
    pcp100_odBoxOk 6
      ⟨167, 171, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_86 :
    pcp100_odBoxOk 6
      ⟨171, 175, 8, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_87 :
    pcp100_odBoxOk 6
      ⟨175, 179, 8, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_88 :
    pcp100_odBoxOk 6
      ⟨179, 187, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_89 :
    pcp100_odBoxOk 6
      ⟨187, 195, 8, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_90 :
    pcp100_odBoxOk 6
      ⟨195, 203, 8, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_91 :
    pcp100_odBoxOk 6
      ⟨203, 211, 8, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_92 :
    pcp100_odBoxOk 6
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_93 :
    pcp100_odBoxOk 6
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_94 :
    pcp100_odBoxOk 6
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_95 :
    pcp100_odBoxOk 6
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_96 :
    pcp100_odBoxOk 6
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_97 :
    pcp100_odBoxOk 6
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_98 :
    pcp100_odBoxOk 6
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_99 :
    pcp100_odBoxOk 6
      ⟨267, 275, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_100 :
    pcp100_odBoxOk 6
      ⟨275, 291, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_101 :
    pcp100_odBoxOk 6
      ⟨291, 307, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_102 :
    pcp100_odBoxOk 6
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_103 :
    pcp100_odBoxOk 6
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_104 :
    pcp100_odBoxOk 6
      ⟨339, 355, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_105 :
    pcp100_odBoxOk 6
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od6_s0_106 :
    pcp100_odBoxOk 6
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp100_od6_s0_boxes_c0 : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨114, 115, 16, 41, 9, 1, true⟩,
   ⟨115, 116, 16, 41, 10, 1, true⟩, ⟨116, 117, 16, 41, 11, 1, true⟩,
   ⟨234, 235, 32, 41, 10, 1, true⟩, ⟨235, 236, 32, 41, 10, 1, true⟩,
   ⟨236, 237, 32, 41, 10, 1, true⟩, ⟨237, 238, 32, 41, 10, 1, true⟩,
   ⟨238, 239, 32, 41, 10, 1, true⟩, ⟨239, 240, 32, 41, 10, 1, true⟩,
   ⟨240, 241, 32, 41, 11, 1, false⟩, ⟨241, 242, 32, 41, 11, 1, false⟩,
   ⟨242, 243, 32, 41, 10, 1, false⟩, ⟨243, 244, 32, 41, 10, 1, false⟩,
   ⟨244, 245, 32, 41, 10, 1, false⟩, ⟨245, 246, 32, 41, 9, 1, false⟩,
   ⟨123, 124, 16, 41, 13, 2, false⟩, ⟨124, 125, 16, 41, 10, 1, false⟩,
   ⟨125, 126, 16, 41, 9, 1, false⟩, ⟨126, 127, 16, 41, 9, 1, false⟩,
   ⟨127, 128, 16, 41, 8, 1, false⟩, ⟨128, 129, 16, 40, 8, 1, false⟩,
   ⟨129, 130, 16, 40, 8, 1, false⟩, ⟨130, 131, 16, 40, 7, 1, false⟩,
   ⟨131, 132, 16, 40, 7, 1, false⟩, ⟨66, 67, 8, 40, 10, 1, false⟩, ⟨67, 68, 8, 40, 9, 1, false⟩,
   ⟨68, 69, 8, 40, 8, 1, false⟩, ⟨69, 70, 8, 40, 7, 1, false⟩, ⟨70, 71, 8, 40, 7, 1, false⟩,
   ⟨71, 72, 8, 40, 7, 1, false⟩, ⟨72, 73, 8, 39, 7, 1, false⟩, ⟨73, 74, 8, 39, 7, 1, false⟩,
   ⟨74, 75, 8, 39, 7, 1, false⟩, ⟨75, 76, 8, 39, 7, 1, false⟩, ⟨76, 77, 8, 39, 7, 1, false⟩,
   ⟨77, 78, 8, 39, 7, 1, false⟩, ⟨78, 79, 8, 39, 7, 1, false⟩, ⟨79, 80, 8, 39, 7, 1, false⟩,
   ⟨80, 81, 8, 38, 7, 1, false⟩, ⟨81, 82, 8, 38, 7, 1, false⟩, ⟨82, 83, 8, 38, 7, 1, false⟩,
   ⟨83, 84, 8, 38, 6, 1, false⟩, ⟨84, 85, 8, 38, 6, 1, false⟩, ⟨85, 86, 8, 38, 6, 1, false⟩,
   ⟨86, 87, 8, 38, 6, 1, false⟩, ⟨87, 88, 8, 38, 6, 1, false⟩, ⟨88, 89, 8, 37, 6, 1, false⟩,
   ⟨89, 90, 8, 37, 6, 1, false⟩, ⟨90, 91, 8, 37, 6, 1, false⟩, ⟨91, 92, 8, 37, 6, 1, false⟩,
   ⟨92, 93, 8, 37, 6, 1, false⟩, ⟨93, 94, 8, 37, 6, 1, false⟩, ⟨94, 95, 8, 37, 6, 1, false⟩,
   ⟨95, 96, 8, 37, 6, 1, false⟩, ⟨96, 97, 8, 36, 6, 1, false⟩, ⟨97, 98, 8, 36, 6, 1, false⟩,
   ⟨98, 99, 8, 36, 6, 1, false⟩, ⟨99, 100, 8, 36, 5, 1, false⟩]
def pcp100_od6_s0_boxes_c1 : List OddFastBox :=
  [⟨100, 101, 8, 36, 5, 1, false⟩, ⟨101, 103, 8, 36, 9, 1, false⟩, ⟨103, 105, 8, 36, 7, 1, false⟩,
   ⟨105, 107, 8, 35, 7, 1, false⟩, ⟨107, 109, 8, 35, 7, 1, false⟩, ⟨109, 111, 8, 35, 7, 1, false⟩,
   ⟨111, 113, 8, 35, 6, 1, false⟩, ⟨113, 115, 8, 34, 6, 1, false⟩, ⟨115, 117, 8, 34, 6, 1, false⟩,
   ⟨117, 119, 8, 34, 5, 1, false⟩, ⟨119, 121, 8, 34, 5, 1, false⟩, ⟨121, 123, 8, 33, 5, 1, false⟩,
   ⟨123, 125, 8, 33, 5, 1, false⟩, ⟨125, 127, 8, 33, 5, 1, false⟩, ⟨127, 129, 8, 33, 5, 1, false⟩,
   ⟨129, 131, 8, 32, 5, 1, false⟩, ⟨131, 135, 8, 32, 7, 1, false⟩, ⟨135, 139, 8, 32, 6, 1, false⟩,
   ⟨139, 143, 8, 31, 6, 1, false⟩, ⟨143, 147, 8, 31, 5, 1, false⟩, ⟨147, 151, 8, 30, 5, 1, false⟩,
   ⟨151, 155, 8, 30, 5, 1, false⟩, ⟨155, 159, 8, 29, 5, 1, false⟩, ⟨159, 163, 8, 29, 5, 1, false⟩,
   ⟨163, 167, 8, 28, 5, 1, false⟩, ⟨167, 171, 8, 28, 5, 1, false⟩, ⟨171, 175, 8, 27, 4, 1, false⟩,
   ⟨175, 179, 8, 27, 4, 1, false⟩, ⟨179, 187, 8, 26, 7, 1, false⟩, ⟨187, 195, 8, 25, 6, 1, false⟩,
   ⟨195, 203, 8, 24, 5, 1, false⟩, ⟨203, 211, 8, 23, 7, 0, false⟩, ⟨211, 219, 8, 22, 5, 0, false⟩,
   ⟨219, 227, 8, 21, 5, 0, false⟩, ⟨227, 235, 8, 20, 5, 0, false⟩, ⟨235, 243, 8, 19, 5, 0, false⟩,
   ⟨243, 251, 8, 18, 5, 0, false⟩, ⟨251, 259, 8, 17, 4, 0, false⟩, ⟨259, 267, 8, 16, 4, 0, false⟩,
   ⟨267, 275, 8, 15, 4, 0, false⟩, ⟨275, 291, 8, 14, 6, 1, false⟩, ⟨291, 307, 8, 12, 6, 0, false⟩,
   ⟨307, 323, 8, 10, 5, 0, false⟩, ⟨323, 339, 8, 8, 5, 0, false⟩, ⟨339, 355, 8, 6, 5, 0, false⟩,
   ⟨710, 739, 16, 4, 4, 0, false⟩, ⟨739, 768, 16, 2, 2, 0, false⟩]
def pcp100_od6_s0_boxes : List OddFastBox :=
  pcp100_od6_s0_boxes_c0 ++ pcp100_od6_s0_boxes_c1
private theorem pcp100_od6_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 6 48 1 768 16
      100 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 6 48 1 768 16
      112 16 (pcp100_od6_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_59 <|
  hr
private theorem pcp100_od6_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 6 48 1 768 16
      100 8 pcp100_od6_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od6_s0_106 <|
  checkOddSegFast_nil (by decide)
theorem pcp100_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 6 48 1 768 16
      112 16 pcp100_od6_s0_boxes = true :=
  pcp100_od6_s0_ok_s0 <|
  pcp100_od6_s0_ok_last

theorem pcp100_od6_s0 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 6
        112 16 768 16) :=
  pcp100_oddSeg 6 112 16 (by decide) 768 16 (by decide)
    pcp100_od6_s0_boxes rfl pcp100_od6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
