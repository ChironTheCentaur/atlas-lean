/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP128Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[101/80,253/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp128_od3_s0_0 :
    pcp128_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_1 :
    pcp128_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_2 :
    pcp128_odBoxOk 3
      ⟨132, 133, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_3 :
    pcp128_odBoxOk 3
      ⟨133, 134, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_4 :
    pcp128_odBoxOk 3
      ⟨134, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_5 :
    pcp128_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_6 :
    pcp128_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_7 :
    pcp128_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_8 :
    pcp128_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_9 :
    pcp128_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_10 :
    pcp128_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_11 :
    pcp128_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_12 :
    pcp128_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_13 :
    pcp128_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_14 :
    pcp128_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_15 :
    pcp128_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_16 :
    pcp128_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_17 :
    pcp128_odBoxOk 3
      ⟨291, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_18 :
    pcp128_odBoxOk 3
      ⟨293, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_19 :
    pcp128_odBoxOk 3
      ⟨295, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_20 :
    pcp128_odBoxOk 3
      ⟨297, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_21 :
    pcp128_odBoxOk 3
      ⟨299, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_22 :
    pcp128_odBoxOk 3
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_23 :
    pcp128_odBoxOk 3
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_24 :
    pcp128_odBoxOk 3
      ⟨305, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_25 :
    pcp128_odBoxOk 3
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_26 :
    pcp128_odBoxOk 3
      ⟨309, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_27 :
    pcp128_odBoxOk 3
      ⟨311, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_28 :
    pcp128_odBoxOk 3
      ⟨315, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_29 :
    pcp128_odBoxOk 3
      ⟨319, 323, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_30 :
    pcp128_odBoxOk 3
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_31 :
    pcp128_odBoxOk 3
      ⟨327, 331, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_32 :
    pcp128_odBoxOk 3
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_33 :
    pcp128_odBoxOk 3
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_34 :
    pcp128_odBoxOk 3
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_35 :
    pcp128_odBoxOk 3
      ⟨343, 347, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_36 :
    pcp128_odBoxOk 3
      ⟨347, 351, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_37 :
    pcp128_odBoxOk 3
      ⟨351, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_38 :
    pcp128_odBoxOk 3
      ⟨359, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_39 :
    pcp128_odBoxOk 3
      ⟨367, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_40 :
    pcp128_odBoxOk 3
      ⟨375, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_41 :
    pcp128_odBoxOk 3
      ⟨383, 391, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_42 :
    pcp128_odBoxOk 3
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_43 :
    pcp128_odBoxOk 3
      ⟨399, 407, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_44 :
    pcp128_odBoxOk 3
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_45 :
    pcp128_odBoxOk 3
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_46 :
    pcp128_odBoxOk 3
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_47 :
    pcp128_odBoxOk 3
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_48 :
    pcp128_odBoxOk 3
      ⟨439, 447, 64, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_49 :
    pcp128_odBoxOk 3
      ⟨447, 463, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_50 :
    pcp128_odBoxOk 3
      ⟨463, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_51 :
    pcp128_odBoxOk 3
      ⟨479, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_52 :
    pcp128_odBoxOk 3
      ⟨495, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_53 :
    pcp128_odBoxOk 3
      ⟨511, 527, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_54 :
    pcp128_odBoxOk 3
      ⟨527, 543, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_55 :
    pcp128_odBoxOk 3
      ⟨543, 559, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_56 :
    pcp128_odBoxOk 3
      ⟨559, 575, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_57 :
    pcp128_odBoxOk 3
      ⟨575, 591, 64, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_58 :
    pcp128_odBoxOk 3
      ⟨591, 607, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_59 :
    pcp128_odBoxOk 3
      ⟨607, 623, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_60 :
    pcp128_odBoxOk 3
      ⟨623, 639, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_61 :
    pcp128_odBoxOk 3
      ⟨639, 655, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_62 :
    pcp128_odBoxOk 3
      ⟨655, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_63 :
    pcp128_odBoxOk 3
      ⟨687, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_64 :
    pcp128_odBoxOk 3
      ⟨719, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_65 :
    pcp128_odBoxOk 3
      ⟨751, 783, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_66 :
    pcp128_odBoxOk 3
      ⟨783, 815, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_67 :
    pcp128_odBoxOk 3
      ⟨815, 847, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_68 :
    pcp128_odBoxOk 3
      ⟨847, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_69 :
    pcp128_odBoxOk 3
      ⟨879, 911, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_70 :
    pcp128_odBoxOk 3
      ⟨911, 943, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_71 :
    pcp128_odBoxOk 3
      ⟨943, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_72 :
    pcp128_odBoxOk 3
      ⟨975, 1007, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_73 :
    pcp128_odBoxOk 3
      ⟨1007, 1039, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_74 :
    pcp128_odBoxOk 3
      ⟨1039, 1103, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_75 :
    pcp128_odBoxOk 3
      ⟨1103, 1167, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_76 :
    pcp128_odBoxOk 3
      ⟨1167, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_77 :
    pcp128_odBoxOk 3
      ⟨1231, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_78 :
    pcp128_odBoxOk 3
      ⟨1295, 1359, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_79 :
    pcp128_odBoxOk 3
      ⟨1359, 1423, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_80 :
    pcp128_odBoxOk 3
      ⟨1423, 1487, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_81 :
    pcp128_odBoxOk 3
      ⟨1487, 1551, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_82 :
    pcp128_odBoxOk 3
      ⟨1551, 1615, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_83 :
    pcp128_odBoxOk 3
      ⟨1615, 1679, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_84 :
    pcp128_odBoxOk 3
      ⟨1679, 1743, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_85 :
    pcp128_odBoxOk 3
      ⟨1743, 1871, 64, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_86 :
    pcp128_odBoxOk 3
      ⟨1871, 1999, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_87 :
    pcp128_odBoxOk 3
      ⟨1999, 2127, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_88 :
    pcp128_odBoxOk 3
      ⟨2127, 2255, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_89 :
    pcp128_odBoxOk 3
      ⟨2255, 2383, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_90 :
    pcp128_odBoxOk 3
      ⟨2383, 2511, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_91 :
    pcp128_odBoxOk 3
      ⟨2511, 2639, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_92 :
    pcp128_odBoxOk 3
      ⟨2639, 2767, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_93 :
    pcp128_odBoxOk 3
      ⟨2767, 2895, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od3_s0_94 :
    pcp128_odBoxOk 3
      ⟨2895, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp128_od3_s0_boxes_c0 : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 1, true⟩, ⟨65, 66, 16, 44, 12, 4, true⟩, ⟨132, 133, 32, 44, 11, 1, true⟩,
   ⟨133, 134, 32, 44, 11, 1, true⟩, ⟨134, 135, 32, 44, 11, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 13, 1, true⟩,
   ⟨139, 140, 32, 44, 13, 1, true⟩, ⟨140, 141, 32, 44, 13, 1, true⟩,
   ⟨141, 142, 32, 44, 13, 1, true⟩, ⟨142, 143, 32, 44, 13, 1, true⟩,
   ⟨143, 144, 32, 44, 13, 1, true⟩, ⟨288, 289, 64, 44, 12, 1, false⟩,
   ⟨289, 290, 64, 44, 11, 1, false⟩, ⟨290, 291, 64, 44, 11, 1, false⟩,
   ⟨291, 293, 64, 44, 15, 1, false⟩, ⟨293, 295, 64, 44, 13, 1, false⟩,
   ⟨295, 297, 64, 44, 12, 1, false⟩, ⟨297, 299, 64, 44, 11, 1, false⟩,
   ⟨299, 301, 64, 44, 11, 1, false⟩, ⟨301, 303, 64, 44, 11, 1, false⟩,
   ⟨303, 305, 64, 44, 11, 1, false⟩, ⟨305, 307, 64, 44, 10, 1, false⟩,
   ⟨307, 309, 64, 44, 10, 1, false⟩, ⟨309, 311, 64, 44, 10, 1, false⟩,
   ⟨311, 315, 64, 44, 12, 1, false⟩, ⟨315, 319, 64, 44, 11, 1, false⟩,
   ⟨319, 323, 64, 44, 10, 1, false⟩, ⟨323, 327, 64, 43, 10, 1, false⟩,
   ⟨327, 331, 64, 43, 9, 1, false⟩, ⟨331, 335, 64, 43, 9, 1, false⟩,
   ⟨335, 339, 64, 43, 9, 1, false⟩, ⟨339, 343, 64, 43, 9, 1, false⟩,
   ⟨343, 347, 64, 43, 8, 1, false⟩, ⟨347, 351, 64, 43, 8, 1, false⟩,
   ⟨351, 359, 64, 43, 11, 1, false⟩, ⟨359, 367, 64, 43, 9, 1, false⟩,
   ⟨367, 375, 64, 43, 9, 1, false⟩, ⟨375, 383, 64, 43, 8, 1, false⟩,
   ⟨383, 391, 64, 43, 8, 1, false⟩, ⟨391, 399, 64, 42, 8, 1, false⟩,
   ⟨399, 407, 64, 42, 7, 1, false⟩, ⟨407, 415, 64, 42, 7, 1, false⟩,
   ⟨415, 423, 64, 42, 7, 1, false⟩, ⟨423, 431, 64, 42, 7, 1, false⟩,
   ⟨431, 439, 64, 42, 7, 1, false⟩, ⟨439, 447, 64, 42, 6, 1, false⟩,
   ⟨447, 463, 64, 42, 9, 1, false⟩, ⟨463, 479, 64, 41, 8, 1, false⟩,
   ⟨479, 495, 64, 41, 7, 1, false⟩, ⟨495, 511, 64, 41, 7, 1, false⟩,
   ⟨511, 527, 64, 41, 6, 1, false⟩, ⟨527, 543, 64, 40, 6, 1, false⟩,
   ⟨543, 559, 64, 40, 6, 1, false⟩, ⟨559, 575, 64, 40, 6, 1, false⟩,
   ⟨575, 591, 64, 40, 5, 1, false⟩, ⟨591, 607, 64, 39, 5, 1, false⟩,
   ⟨607, 623, 64, 39, 5, 1, false⟩]
def pcp128_od3_s0_boxes_c1 : List OddFastBox :=
  [⟨623, 639, 64, 39, 5, 1, false⟩, ⟨639, 655, 64, 39, 5, 1, false⟩,
   ⟨655, 687, 64, 38, 7, 1, false⟩, ⟨687, 719, 64, 38, 6, 1, false⟩,
   ⟨719, 751, 64, 37, 6, 1, false⟩, ⟨751, 783, 64, 37, 5, 1, false⟩,
   ⟨783, 815, 64, 36, 7, 0, false⟩, ⟨815, 847, 64, 36, 6, 0, false⟩,
   ⟨847, 879, 64, 35, 5, 0, false⟩, ⟨879, 911, 64, 35, 5, 0, false⟩,
   ⟨911, 943, 64, 34, 5, 0, false⟩, ⟨943, 975, 64, 34, 5, 0, false⟩,
   ⟨975, 1007, 64, 33, 4, 0, false⟩, ⟨1007, 1039, 64, 33, 4, 0, false⟩,
   ⟨1039, 1103, 64, 32, 7, 1, false⟩, ⟨1103, 1167, 64, 31, 6, 0, false⟩,
   ⟨1167, 1231, 64, 30, 5, 0, false⟩, ⟨1231, 1295, 64, 29, 5, 0, false⟩,
   ⟨1295, 1359, 64, 28, 5, 0, false⟩, ⟨1359, 1423, 64, 27, 4, 0, false⟩,
   ⟨1423, 1487, 64, 26, 4, 0, false⟩, ⟨1487, 1551, 64, 25, 4, 0, false⟩,
   ⟨1551, 1615, 64, 24, 4, 0, false⟩, ⟨1615, 1679, 64, 23, 4, 0, false⟩,
   ⟨1679, 1743, 64, 22, 4, 0, false⟩, ⟨1743, 1871, 64, 21, 7, 1, false⟩,
   ⟨1871, 1999, 64, 19, 6, 0, false⟩, ⟨1999, 2127, 64, 17, 5, 0, false⟩,
   ⟨2127, 2255, 64, 15, 5, 0, false⟩, ⟨2255, 2383, 64, 13, 5, 0, false⟩,
   ⟨2383, 2511, 64, 11, 4, 0, false⟩, ⟨2511, 2639, 64, 9, 4, 0, false⟩,
   ⟨2639, 2767, 64, 7, 4, 0, false⟩, ⟨2767, 2895, 64, 5, 4, 0, false⟩,
   ⟨2895, 3072, 64, 3, 3, 0, false⟩]
def pcp128_od3_s0_boxes : List OddFastBox :=
  pcp128_od3_s0_boxes_c0 ++ pcp128_od3_s0_boxes_c1
private theorem pcp128_od3_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 3 48 1 3072 64
      623 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 3 48 1 3072 64
      64 16 (pcp128_od3_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_59 <|
  hr
private theorem pcp128_od3_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 3 48 1 3072 64
      623 64 pcp128_od3_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od3_s0_94 <|
  checkOddSegFast_nil (by decide)
theorem pcp128_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 3 48 1 3072 64
      64 16 pcp128_od3_s0_boxes = true :=
  pcp128_od3_s0_ok_s0 <|
  pcp128_od3_s0_ok_last

theorem pcp128_od3_s0 :
    OnRect 1018 1021 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 3
        64 16 3072 64) :=
  pcp128_oddSeg 3 64 16 (by decide) 3072 64 (by decide)
    pcp128_od3_s0_boxes rfl pcp128_od3_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
