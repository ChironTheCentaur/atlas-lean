/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP131Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,2051/4000]x[273/200,2187/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp131_od4_s0_0 :
    pcp131_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_1 :
    pcp131_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_2 :
    pcp131_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_3 :
    pcp131_odBoxOk 4
      ⟨85, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_4 :
    pcp131_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_5 :
    pcp131_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_6 :
    pcp131_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_7 :
    pcp131_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_8 :
    pcp131_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_9 :
    pcp131_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_10 :
    pcp131_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_11 :
    pcp131_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_12 :
    pcp131_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_13 :
    pcp131_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_14 :
    pcp131_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_15 :
    pcp131_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_16 :
    pcp131_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_17 :
    pcp131_odBoxOk 4
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_18 :
    pcp131_odBoxOk 4
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_19 :
    pcp131_odBoxOk 4
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_20 :
    pcp131_odBoxOk 4
      ⟨196, 197, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_21 :
    pcp131_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_22 :
    pcp131_odBoxOk 4
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_23 :
    pcp131_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_24 :
    pcp131_odBoxOk 4
      ⟨200, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_25 :
    pcp131_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_26 :
    pcp131_odBoxOk 4
      ⟨101, 102, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_27 :
    pcp131_odBoxOk 4
      ⟨102, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_28 :
    pcp131_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_29 :
    pcp131_odBoxOk 4
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_30 :
    pcp131_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_31 :
    pcp131_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_32 :
    pcp131_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_33 :
    pcp131_odBoxOk 4
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_34 :
    pcp131_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_35 :
    pcp131_odBoxOk 4
      ⟨55, 56, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_36 :
    pcp131_odBoxOk 4
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_37 :
    pcp131_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_38 :
    pcp131_odBoxOk 4
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_39 :
    pcp131_odBoxOk 4
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_40 :
    pcp131_odBoxOk 4
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_41 :
    pcp131_odBoxOk 4
      ⟨61, 62, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_42 :
    pcp131_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_43 :
    pcp131_odBoxOk 4
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_44 :
    pcp131_odBoxOk 4
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_45 :
    pcp131_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_46 :
    pcp131_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_47 :
    pcp131_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_48 :
    pcp131_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_49 :
    pcp131_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_50 :
    pcp131_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_51 :
    pcp131_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_52 :
    pcp131_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_53 :
    pcp131_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_54 :
    pcp131_odBoxOk 4
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_55 :
    pcp131_odBoxOk 4
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_56 :
    pcp131_odBoxOk 4
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_57 :
    pcp131_odBoxOk 4
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_58 :
    pcp131_odBoxOk 4
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_59 :
    pcp131_odBoxOk 4
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_60 :
    pcp131_odBoxOk 4
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_61 :
    pcp131_odBoxOk 4
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_62 :
    pcp131_odBoxOk 4
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_63 :
    pcp131_odBoxOk 4
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_64 :
    pcp131_odBoxOk 4
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_65 :
    pcp131_odBoxOk 4
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_66 :
    pcp131_odBoxOk 4
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_67 :
    pcp131_odBoxOk 4
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_68 :
    pcp131_odBoxOk 4
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_69 :
    pcp131_odBoxOk 4
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_70 :
    pcp131_odBoxOk 4
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_71 :
    pcp131_odBoxOk 4
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_72 :
    pcp131_odBoxOk 4
      ⟨46, 47, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_73 :
    pcp131_odBoxOk 4
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_74 :
    pcp131_odBoxOk 4
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_75 :
    pcp131_odBoxOk 4
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_76 :
    pcp131_odBoxOk 4
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_77 :
    pcp131_odBoxOk 4
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_78 :
    pcp131_odBoxOk 4
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_79 :
    pcp131_odBoxOk 4
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_80 :
    pcp131_odBoxOk 4
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_81 :
    pcp131_odBoxOk 4
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_82 :
    pcp131_odBoxOk 4
      ⟨28, 29, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_83 :
    pcp131_odBoxOk 4
      ⟨29, 30, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_84 :
    pcp131_odBoxOk 4
      ⟨30, 31, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_85 :
    pcp131_odBoxOk 4
      ⟨31, 32, 2, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_86 :
    pcp131_odBoxOk 4
      ⟨32, 33, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_87 :
    pcp131_odBoxOk 4
      ⟨33, 34, 2, 32, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_88 :
    pcp131_odBoxOk 4
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_89 :
    pcp131_odBoxOk 4
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_90 :
    pcp131_odBoxOk 4
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_91 :
    pcp131_odBoxOk 4
      ⟨37, 39, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_92 :
    pcp131_odBoxOk 4
      ⟨39, 41, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_93 :
    pcp131_odBoxOk 4
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_94 :
    pcp131_odBoxOk 4
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_95 :
    pcp131_odBoxOk 4
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_96 :
    pcp131_odBoxOk 4
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_97 :
    pcp131_odBoxOk 4
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_98 :
    pcp131_odBoxOk 4
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_99 :
    pcp131_odBoxOk 4
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_100 :
    pcp131_odBoxOk 4
      ⟨55, 59, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_101 :
    pcp131_odBoxOk 4
      ⟨59, 63, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_102 :
    pcp131_odBoxOk 4
      ⟨63, 67, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_103 :
    pcp131_odBoxOk 4
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_104 :
    pcp131_odBoxOk 4
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_105 :
    pcp131_odBoxOk 4
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_106 :
    pcp131_odBoxOk 4
      ⟨79, 83, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_107 :
    pcp131_odBoxOk 4
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_108 :
    pcp131_odBoxOk 4
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od4_s0_109 :
    pcp131_odBoxOk 4
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 83, 16, 43, 12, 4, true⟩, ⟨83, 85, 16, 43, 11, 1, true⟩,
   ⟨85, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨92, 93, 16, 43, 11, 1, false⟩, ⟨186, 187, 32, 43, 10, 1, false⟩,
   ⟨187, 188, 32, 43, 10, 1, false⟩, ⟨188, 189, 32, 43, 10, 1, false⟩,
   ⟨189, 190, 32, 43, 11, 1, false⟩, ⟨190, 191, 32, 43, 11, 1, false⟩,
   ⟨191, 192, 32, 43, 11, 1, false⟩, ⟨192, 193, 32, 42, 11, 1, false⟩,
   ⟨193, 194, 32, 42, 12, 1, false⟩, ⟨194, 195, 32, 42, 12, 1, false⟩,
   ⟨195, 196, 32, 42, 12, 1, false⟩, ⟨196, 197, 32, 42, 12, 1, false⟩,
   ⟨197, 198, 32, 42, 11, 1, false⟩, ⟨198, 199, 32, 42, 11, 1, false⟩,
   ⟨199, 200, 32, 42, 11, 1, false⟩, ⟨200, 201, 32, 42, 10, 1, false⟩,
   ⟨201, 202, 32, 42, 10, 1, false⟩, ⟨101, 102, 16, 42, 13, 1, false⟩,
   ⟨102, 103, 16, 42, 11, 1, false⟩, ⟨103, 104, 16, 42, 10, 1, false⟩,
   ⟨104, 105, 16, 42, 9, 1, false⟩, ⟨105, 106, 16, 42, 9, 1, false⟩,
   ⟨106, 107, 16, 42, 9, 1, false⟩, ⟨107, 108, 16, 42, 9, 1, false⟩,
   ⟨108, 109, 16, 42, 8, 1, false⟩, ⟨109, 110, 16, 42, 8, 1, false⟩,
   ⟨55, 56, 8, 42, 11, 1, false⟩, ⟨56, 57, 8, 41, 9, 1, false⟩, ⟨57, 58, 8, 41, 9, 1, false⟩,
   ⟨58, 59, 8, 41, 9, 1, false⟩, ⟨59, 60, 8, 41, 8, 1, false⟩, ⟨60, 61, 8, 41, 8, 1, false⟩,
   ⟨61, 62, 8, 41, 8, 1, false⟩, ⟨62, 63, 8, 41, 8, 1, false⟩, ⟨63, 64, 8, 41, 7, 1, false⟩,
   ⟨64, 65, 8, 40, 7, 1, false⟩, ⟨65, 66, 8, 40, 7, 1, false⟩, ⟨66, 67, 8, 40, 7, 1, false⟩,
   ⟨67, 68, 8, 40, 7, 1, false⟩, ⟨68, 69, 8, 40, 7, 1, false⟩, ⟨69, 70, 8, 40, 7, 1, false⟩,
   ⟨70, 71, 8, 40, 7, 1, false⟩, ⟨71, 72, 8, 40, 7, 1, false⟩, ⟨72, 73, 8, 39, 7, 1, false⟩,
   ⟨73, 74, 8, 39, 7, 1, false⟩, ⟨74, 75, 8, 39, 7, 1, false⟩, ⟨75, 76, 8, 39, 7, 1, false⟩,
   ⟨76, 77, 8, 39, 7, 1, false⟩, ⟨77, 78, 8, 39, 7, 1, false⟩, ⟨78, 79, 8, 39, 7, 1, false⟩,
   ⟨79, 80, 8, 39, 7, 1, false⟩]
def pcp131_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨80, 81, 8, 38, 7, 1, false⟩, ⟨81, 82, 8, 38, 7, 1, false⟩, ⟨82, 83, 8, 38, 7, 1, false⟩,
   ⟨83, 84, 8, 38, 7, 1, false⟩, ⟨84, 85, 8, 38, 7, 1, false⟩, ⟨85, 86, 8, 38, 7, 1, false⟩,
   ⟨86, 87, 8, 38, 7, 1, false⟩, ⟨87, 88, 8, 38, 7, 1, false⟩, ⟨88, 89, 8, 37, 7, 1, false⟩,
   ⟨89, 90, 8, 37, 7, 1, false⟩, ⟨90, 91, 8, 37, 7, 1, false⟩, ⟨91, 92, 8, 37, 6, 1, false⟩,
   ⟨46, 47, 4, 37, 9, 1, false⟩, ⟨47, 48, 4, 37, 7, 1, false⟩, ⟨48, 49, 4, 36, 7, 1, false⟩,
   ⟨49, 50, 4, 36, 7, 1, false⟩, ⟨50, 51, 4, 36, 6, 1, false⟩, ⟨51, 52, 4, 36, 6, 1, false⟩,
   ⟨52, 53, 4, 35, 6, 1, false⟩, ⟨53, 54, 4, 35, 5, 1, false⟩, ⟨54, 55, 4, 35, 5, 1, false⟩,
   ⟨55, 56, 4, 35, 5, 1, false⟩, ⟨28, 29, 2, 34, 8, 1, false⟩, ⟨29, 30, 2, 34, 7, 1, false⟩,
   ⟨30, 31, 2, 33, 6, 1, false⟩, ⟨31, 32, 2, 33, 5, 1, false⟩, ⟨32, 33, 2, 32, 5, 1, false⟩,
   ⟨33, 34, 2, 32, 9, 0, false⟩, ⟨34, 35, 2, 31, 6, 0, false⟩, ⟨35, 36, 2, 31, 5, 0, false⟩,
   ⟨36, 37, 2, 30, 5, 0, false⟩, ⟨37, 39, 2, 30, 7, 1, false⟩, ⟨39, 41, 2, 29, 7, 0, false⟩,
   ⟨41, 43, 2, 28, 6, 0, false⟩, ⟨43, 45, 2, 27, 5, 0, false⟩, ⟨45, 47, 2, 26, 5, 0, false⟩,
   ⟨47, 49, 2, 25, 5, 0, false⟩, ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 4, 0, false⟩,
   ⟨53, 55, 2, 22, 4, 0, false⟩, ⟨55, 59, 2, 21, 7, 0, false⟩, ⟨59, 63, 2, 19, 6, 0, false⟩,
   ⟨63, 67, 2, 17, 5, 0, false⟩, ⟨67, 71, 2, 15, 5, 0, false⟩, ⟨71, 75, 2, 13, 5, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 4, 0, false⟩, ⟨83, 87, 2, 7, 4, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
def pcp131_od4_s0_boxes : List OddFastBox :=
  pcp131_od4_s0_boxes_c0 ++ pcp131_od4_s0_boxes_c1
private theorem pcp131_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 4 48 1 96 2
      80 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 4 48 1 96 2
      80 16 (pcp131_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_59 <|
  hr
private theorem pcp131_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 4 48 1 96 2
      80 8 pcp131_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od4_s0_109 <|
  checkOddSegFast_nil (by decide)
theorem pcp131_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 4 48 1 96 2
      80 16 pcp131_od4_s0_boxes = true :=
  pcp131_od4_s0_ok_s0 <|
  pcp131_od4_s0_ok_last

theorem pcp131_od4_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 4
        80 16 96 2) :=
  pcp131_oddSeg 4 80 16 (by decide) 96 2 (by decide)
    pcp131_od4_s0_boxes rfl pcp131_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
