/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP086Core

/-!
# Parent Odd Continuum Chunk 6 for `[64/125,1027/2000]x[261/200,263/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp086_od6_s0_0 :
    pcp086_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_1 :
    pcp086_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_2 :
    pcp086_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_3 :
    pcp086_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_4 :
    pcp086_odBoxOk 6
      ⟨116, 117, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_5 :
    pcp086_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_6 :
    pcp086_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_7 :
    pcp086_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_8 :
    pcp086_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_9 :
    pcp086_odBoxOk 6
      ⟨238, 239, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_10 :
    pcp086_odBoxOk 6
      ⟨239, 240, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_11 :
    pcp086_odBoxOk 6
      ⟨240, 241, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_12 :
    pcp086_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_13 :
    pcp086_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_14 :
    pcp086_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_15 :
    pcp086_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_16 :
    pcp086_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_17 :
    pcp086_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_18 :
    pcp086_odBoxOk 6
      ⟨247, 249, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_19 :
    pcp086_odBoxOk 6
      ⟨249, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_20 :
    pcp086_odBoxOk 6
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_21 :
    pcp086_odBoxOk 6
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_22 :
    pcp086_odBoxOk 6
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_23 :
    pcp086_odBoxOk 6
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_24 :
    pcp086_odBoxOk 6
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_25 :
    pcp086_odBoxOk 6
      ⟨261, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_26 :
    pcp086_odBoxOk 6
      ⟨263, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_27 :
    pcp086_odBoxOk 6
      ⟨265, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_28 :
    pcp086_odBoxOk 6
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_29 :
    pcp086_odBoxOk 6
      ⟨273, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_30 :
    pcp086_odBoxOk 6
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_31 :
    pcp086_odBoxOk 6
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_32 :
    pcp086_odBoxOk 6
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_33 :
    pcp086_odBoxOk 6
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_34 :
    pcp086_odBoxOk 6
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_35 :
    pcp086_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_36 :
    pcp086_odBoxOk 6
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_37 :
    pcp086_odBoxOk 6
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_38 :
    pcp086_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_39 :
    pcp086_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_40 :
    pcp086_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_41 :
    pcp086_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_42 :
    pcp086_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_43 :
    pcp086_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_44 :
    pcp086_odBoxOk 6
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_45 :
    pcp086_odBoxOk 6
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_46 :
    pcp086_odBoxOk 6
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_47 :
    pcp086_odBoxOk 6
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_48 :
    pcp086_odBoxOk 6
      ⟨349, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_49 :
    pcp086_odBoxOk 6
      ⟨353, 357, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_50 :
    pcp086_odBoxOk 6
      ⟨357, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_51 :
    pcp086_odBoxOk 6
      ⟨361, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_52 :
    pcp086_odBoxOk 6
      ⟨365, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_53 :
    pcp086_odBoxOk 6
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_54 :
    pcp086_odBoxOk 6
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_55 :
    pcp086_odBoxOk 6
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_56 :
    pcp086_odBoxOk 6
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_57 :
    pcp086_odBoxOk 6
      ⟨385, 389, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_58 :
    pcp086_odBoxOk 6
      ⟨389, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_59 :
    pcp086_odBoxOk 6
      ⟨393, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_60 :
    pcp086_odBoxOk 6
      ⟨397, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_61 :
    pcp086_odBoxOk 6
      ⟨401, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_62 :
    pcp086_odBoxOk 6
      ⟨405, 413, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_63 :
    pcp086_odBoxOk 6
      ⟨413, 421, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_64 :
    pcp086_odBoxOk 6
      ⟨421, 429, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_65 :
    pcp086_odBoxOk 6
      ⟨429, 437, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_66 :
    pcp086_odBoxOk 6
      ⟨437, 445, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_67 :
    pcp086_odBoxOk 6
      ⟨445, 453, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_68 :
    pcp086_odBoxOk 6
      ⟨453, 461, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_69 :
    pcp086_odBoxOk 6
      ⟨461, 469, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_70 :
    pcp086_odBoxOk 6
      ⟨469, 477, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_71 :
    pcp086_odBoxOk 6
      ⟨477, 485, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_72 :
    pcp086_odBoxOk 6
      ⟨485, 493, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_73 :
    pcp086_odBoxOk 6
      ⟨493, 501, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_74 :
    pcp086_odBoxOk 6
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_75 :
    pcp086_odBoxOk 6
      ⟨509, 517, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_76 :
    pcp086_odBoxOk 6
      ⟨517, 525, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_77 :
    pcp086_odBoxOk 6
      ⟨525, 541, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_78 :
    pcp086_odBoxOk 6
      ⟨541, 557, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_79 :
    pcp086_odBoxOk 6
      ⟨557, 573, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_80 :
    pcp086_odBoxOk 6
      ⟨573, 589, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_81 :
    pcp086_odBoxOk 6
      ⟨589, 605, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_82 :
    pcp086_odBoxOk 6
      ⟨605, 621, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_83 :
    pcp086_odBoxOk 6
      ⟨621, 637, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_84 :
    pcp086_odBoxOk 6
      ⟨637, 653, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_85 :
    pcp086_odBoxOk 6
      ⟨653, 669, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_86 :
    pcp086_odBoxOk 6
      ⟨669, 685, 32, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_87 :
    pcp086_odBoxOk 6
      ⟨685, 701, 32, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_88 :
    pcp086_odBoxOk 6
      ⟨701, 717, 32, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_89 :
    pcp086_odBoxOk 6
      ⟨717, 749, 32, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_90 :
    pcp086_odBoxOk 6
      ⟨749, 781, 32, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_91 :
    pcp086_odBoxOk 6
      ⟨781, 813, 32, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_92 :
    pcp086_odBoxOk 6
      ⟨813, 845, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_93 :
    pcp086_odBoxOk 6
      ⟨845, 877, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_94 :
    pcp086_odBoxOk 6
      ⟨877, 909, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_95 :
    pcp086_odBoxOk 6
      ⟨909, 941, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_96 :
    pcp086_odBoxOk 6
      ⟨941, 973, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_97 :
    pcp086_odBoxOk 6
      ⟨973, 1005, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_98 :
    pcp086_odBoxOk 6
      ⟨1005, 1037, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_99 :
    pcp086_odBoxOk 6
      ⟨1037, 1069, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_100 :
    pcp086_odBoxOk 6
      ⟨1069, 1101, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_101 :
    pcp086_odBoxOk 6
      ⟨1101, 1165, 32, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_102 :
    pcp086_odBoxOk 6
      ⟨1165, 1229, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_103 :
    pcp086_odBoxOk 6
      ⟨1229, 1293, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_104 :
    pcp086_odBoxOk 6
      ⟨1293, 1357, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_105 :
    pcp086_odBoxOk 6
      ⟨1357, 1421, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_106 :
    pcp086_odBoxOk 6
      ⟨2842, 2957, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od6_s0_107 :
    pcp086_odBoxOk 6
      ⟨2957, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp086_od6_s0_boxes_c0 : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 10, 1, true⟩,
   ⟨116, 117, 16, 41, 12, 1, true⟩, ⟨234, 235, 32, 41, 10, 1, true⟩,
   ⟨235, 236, 32, 41, 10, 1, true⟩, ⟨236, 237, 32, 41, 11, 1, true⟩,
   ⟨237, 238, 32, 41, 11, 1, true⟩, ⟨238, 239, 32, 41, 12, 1, true⟩,
   ⟨239, 240, 32, 41, 12, 1, true⟩, ⟨240, 241, 32, 41, 13, 1, false⟩,
   ⟨241, 242, 32, 41, 12, 1, false⟩, ⟨242, 243, 32, 41, 11, 1, false⟩,
   ⟨243, 244, 32, 41, 11, 1, false⟩, ⟨244, 245, 32, 41, 10, 1, false⟩,
   ⟨245, 246, 32, 41, 10, 1, false⟩, ⟨246, 247, 32, 41, 9, 1, false⟩,
   ⟨247, 249, 32, 41, 13, 1, false⟩, ⟨249, 251, 32, 41, 10, 1, false⟩,
   ⟨251, 253, 32, 41, 9, 1, false⟩, ⟨253, 255, 32, 41, 9, 1, false⟩,
   ⟨255, 257, 32, 41, 8, 1, false⟩, ⟨257, 259, 32, 40, 8, 1, false⟩,
   ⟨259, 261, 32, 40, 8, 1, false⟩, ⟨261, 263, 32, 40, 7, 1, false⟩,
   ⟨263, 265, 32, 40, 7, 1, false⟩, ⟨265, 269, 32, 40, 9, 1, false⟩,
   ⟨269, 273, 32, 40, 9, 1, false⟩, ⟨273, 277, 32, 40, 8, 1, false⟩,
   ⟨277, 281, 32, 40, 7, 1, false⟩, ⟨281, 285, 32, 40, 7, 1, false⟩,
   ⟨285, 289, 32, 40, 7, 1, false⟩, ⟨289, 293, 32, 39, 7, 1, false⟩,
   ⟨293, 297, 32, 39, 7, 1, false⟩, ⟨297, 301, 32, 39, 7, 1, false⟩,
   ⟨301, 305, 32, 39, 7, 1, false⟩, ⟨305, 309, 32, 39, 7, 1, false⟩,
   ⟨309, 313, 32, 39, 7, 1, false⟩, ⟨313, 317, 32, 39, 7, 1, false⟩,
   ⟨317, 321, 32, 39, 7, 1, false⟩, ⟨321, 325, 32, 38, 7, 1, false⟩,
   ⟨325, 329, 32, 38, 7, 1, false⟩, ⟨329, 333, 32, 38, 7, 1, false⟩,
   ⟨333, 337, 32, 38, 6, 1, false⟩, ⟨337, 341, 32, 38, 6, 1, false⟩,
   ⟨341, 345, 32, 38, 6, 1, false⟩, ⟨345, 349, 32, 38, 6, 1, false⟩,
   ⟨349, 353, 32, 38, 6, 1, false⟩, ⟨353, 357, 32, 37, 6, 1, false⟩,
   ⟨357, 361, 32, 37, 6, 1, false⟩, ⟨361, 365, 32, 37, 6, 1, false⟩,
   ⟨365, 369, 32, 37, 6, 1, false⟩, ⟨369, 373, 32, 37, 6, 1, false⟩,
   ⟨373, 377, 32, 37, 6, 1, false⟩, ⟨377, 381, 32, 37, 6, 1, false⟩,
   ⟨381, 385, 32, 37, 6, 1, false⟩, ⟨385, 389, 32, 36, 6, 1, false⟩,
   ⟨389, 393, 32, 36, 6, 1, false⟩, ⟨393, 397, 32, 36, 6, 1, false⟩]
def pcp086_od6_s0_boxes_c1 : List OddFastBox :=
  [⟨397, 401, 32, 36, 5, 1, false⟩, ⟨401, 405, 32, 36, 5, 1, false⟩,
   ⟨405, 413, 32, 36, 9, 1, false⟩, ⟨413, 421, 32, 36, 7, 1, false⟩,
   ⟨421, 429, 32, 35, 7, 1, false⟩, ⟨429, 437, 32, 35, 7, 1, false⟩,
   ⟨437, 445, 32, 35, 7, 1, false⟩, ⟨445, 453, 32, 35, 6, 1, false⟩,
   ⟨453, 461, 32, 34, 6, 1, false⟩, ⟨461, 469, 32, 34, 6, 1, false⟩,
   ⟨469, 477, 32, 34, 5, 1, false⟩, ⟨477, 485, 32, 34, 5, 1, false⟩,
   ⟨485, 493, 32, 33, 5, 1, false⟩, ⟨493, 501, 32, 33, 5, 1, false⟩,
   ⟨501, 509, 32, 33, 5, 1, false⟩, ⟨509, 517, 32, 33, 5, 1, false⟩,
   ⟨517, 525, 32, 32, 5, 1, false⟩, ⟨525, 541, 32, 32, 7, 1, false⟩,
   ⟨541, 557, 32, 32, 6, 1, false⟩, ⟨557, 573, 32, 31, 6, 1, false⟩,
   ⟨573, 589, 32, 31, 5, 1, false⟩, ⟨589, 605, 32, 30, 5, 1, false⟩,
   ⟨605, 621, 32, 30, 5, 1, false⟩, ⟨621, 637, 32, 29, 5, 1, false⟩,
   ⟨637, 653, 32, 29, 5, 1, false⟩, ⟨653, 669, 32, 28, 5, 1, false⟩,
   ⟨669, 685, 32, 28, 5, 1, false⟩, ⟨685, 701, 32, 27, 4, 1, false⟩,
   ⟨701, 717, 32, 27, 4, 1, false⟩, ⟨717, 749, 32, 26, 7, 1, false⟩,
   ⟨749, 781, 32, 25, 6, 1, false⟩, ⟨781, 813, 32, 24, 5, 1, false⟩,
   ⟨813, 845, 32, 23, 7, 0, false⟩, ⟨845, 877, 32, 22, 5, 0, false⟩,
   ⟨877, 909, 32, 21, 5, 0, false⟩, ⟨909, 941, 32, 20, 5, 0, false⟩,
   ⟨941, 973, 32, 19, 5, 0, false⟩, ⟨973, 1005, 32, 18, 5, 0, false⟩,
   ⟨1005, 1037, 32, 17, 4, 0, false⟩, ⟨1037, 1069, 32, 16, 4, 0, false⟩,
   ⟨1069, 1101, 32, 15, 4, 0, false⟩, ⟨1101, 1165, 32, 14, 6, 1, false⟩,
   ⟨1165, 1229, 32, 12, 6, 0, false⟩, ⟨1229, 1293, 32, 10, 5, 0, false⟩,
   ⟨1293, 1357, 32, 8, 5, 0, false⟩, ⟨1357, 1421, 32, 6, 5, 0, false⟩,
   ⟨2842, 2957, 64, 4, 4, 0, false⟩, ⟨2957, 3072, 64, 2, 2, 0, false⟩]
def pcp086_od6_s0_boxes : List OddFastBox :=
  pcp086_od6_s0_boxes_c0 ++ pcp086_od6_s0_boxes_c1
private theorem pcp086_od6_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 6 48 1 3072 64
      397 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 6 48 1 3072 64
      112 16 (pcp086_od6_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_59 <|
  hr
private theorem pcp086_od6_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 6 48 1 3072 64
      397 32 pcp086_od6_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od6_s0_107 <|
  checkOddSegFast_nil (by decide)
theorem pcp086_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 6 48 1 3072 64
      112 16 pcp086_od6_s0_boxes = true :=
  pcp086_od6_s0_ok_s0 <|
  pcp086_od6_s0_ok_last

theorem pcp086_od6_s0 :
    OnRect 1024 1027 2610 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp086_alpha 48 1 6
        112 16 3072 64) :=
  pcp086_oddSeg 6 112 16 (by decide) 3072 64 (by decide)
    pcp086_od6_s0_boxes rfl pcp086_od6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
