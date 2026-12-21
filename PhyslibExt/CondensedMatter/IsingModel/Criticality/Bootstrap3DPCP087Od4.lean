/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP087Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[87/64,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp087_od4_s0_0 :
    pcp087_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_1 :
    pcp087_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_2 :
    pcp087_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_3 :
    pcp087_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_4 :
    pcp087_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_5 :
    pcp087_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_6 :
    pcp087_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_7 :
    pcp087_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_8 :
    pcp087_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_9 :
    pcp087_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_10 :
    pcp087_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_11 :
    pcp087_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_12 :
    pcp087_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_13 :
    pcp087_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_14 :
    pcp087_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_15 :
    pcp087_odBoxOk 4
      ⟨192, 193, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_16 :
    pcp087_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_17 :
    pcp087_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_18 :
    pcp087_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_19 :
    pcp087_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_20 :
    pcp087_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_21 :
    pcp087_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_22 :
    pcp087_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_23 :
    pcp087_odBoxOk 4
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_24 :
    pcp087_odBoxOk 4
      ⟨394, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_25 :
    pcp087_odBoxOk 4
      ⟨395, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_26 :
    pcp087_odBoxOk 4
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_27 :
    pcp087_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_28 :
    pcp087_odBoxOk 4
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_29 :
    pcp087_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_30 :
    pcp087_odBoxOk 4
      ⟨405, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_31 :
    pcp087_odBoxOk 4
      ⟨409, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_32 :
    pcp087_odBoxOk 4
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_33 :
    pcp087_odBoxOk 4
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_34 :
    pcp087_odBoxOk 4
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_35 :
    pcp087_odBoxOk 4
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_36 :
    pcp087_odBoxOk 4
      ⟨429, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_37 :
    pcp087_odBoxOk 4
      ⟨433, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_38 :
    pcp087_odBoxOk 4
      ⟨437, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_39 :
    pcp087_odBoxOk 4
      ⟨445, 453, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_40 :
    pcp087_odBoxOk 4
      ⟨453, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_41 :
    pcp087_odBoxOk 4
      ⟨461, 469, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_42 :
    pcp087_odBoxOk 4
      ⟨469, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_43 :
    pcp087_odBoxOk 4
      ⟨477, 485, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_44 :
    pcp087_odBoxOk 4
      ⟨485, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_45 :
    pcp087_odBoxOk 4
      ⟨493, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_46 :
    pcp087_odBoxOk 4
      ⟨501, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_47 :
    pcp087_odBoxOk 4
      ⟨509, 517, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_48 :
    pcp087_odBoxOk 4
      ⟨517, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_49 :
    pcp087_odBoxOk 4
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_50 :
    pcp087_odBoxOk 4
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_51 :
    pcp087_odBoxOk 4
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_52 :
    pcp087_odBoxOk 4
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_53 :
    pcp087_odBoxOk 4
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_54 :
    pcp087_odBoxOk 4
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_55 :
    pcp087_odBoxOk 4
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_56 :
    pcp087_odBoxOk 4
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_57 :
    pcp087_odBoxOk 4
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_58 :
    pcp087_odBoxOk 4
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_59 :
    pcp087_odBoxOk 4
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_60 :
    pcp087_odBoxOk 4
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_61 :
    pcp087_odBoxOk 4
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_62 :
    pcp087_odBoxOk 4
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_63 :
    pcp087_odBoxOk 4
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_64 :
    pcp087_odBoxOk 4
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_65 :
    pcp087_odBoxOk 4
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_66 :
    pcp087_odBoxOk 4
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_67 :
    pcp087_odBoxOk 4
      ⟨669, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_68 :
    pcp087_odBoxOk 4
      ⟨677, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_69 :
    pcp087_odBoxOk 4
      ⟨685, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_70 :
    pcp087_odBoxOk 4
      ⟨693, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_71 :
    pcp087_odBoxOk 4
      ⟨701, 709, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_72 :
    pcp087_odBoxOk 4
      ⟨709, 717, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_73 :
    pcp087_odBoxOk 4
      ⟨717, 725, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_74 :
    pcp087_odBoxOk 4
      ⟨725, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_75 :
    pcp087_odBoxOk 4
      ⟨733, 741, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_76 :
    pcp087_odBoxOk 4
      ⟨741, 757, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_77 :
    pcp087_odBoxOk 4
      ⟨757, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_78 :
    pcp087_odBoxOk 4
      ⟨773, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_79 :
    pcp087_odBoxOk 4
      ⟨789, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_80 :
    pcp087_odBoxOk 4
      ⟨805, 821, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_81 :
    pcp087_odBoxOk 4
      ⟨821, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_82 :
    pcp087_odBoxOk 4
      ⟨837, 853, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_83 :
    pcp087_odBoxOk 4
      ⟨853, 869, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_84 :
    pcp087_odBoxOk 4
      ⟨869, 885, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_85 :
    pcp087_odBoxOk 4
      ⟨885, 901, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_86 :
    pcp087_odBoxOk 4
      ⟨901, 917, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_87 :
    pcp087_odBoxOk 4
      ⟨917, 933, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_88 :
    pcp087_odBoxOk 4
      ⟨933, 965, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_89 :
    pcp087_odBoxOk 4
      ⟨965, 997, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_90 :
    pcp087_odBoxOk 4
      ⟨997, 1029, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_91 :
    pcp087_odBoxOk 4
      ⟨1029, 1061, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_92 :
    pcp087_odBoxOk 4
      ⟨1061, 1093, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_93 :
    pcp087_odBoxOk 4
      ⟨1093, 1125, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_94 :
    pcp087_odBoxOk 4
      ⟨1125, 1157, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_95 :
    pcp087_odBoxOk 4
      ⟨1157, 1189, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_96 :
    pcp087_odBoxOk 4
      ⟨1189, 1221, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_97 :
    pcp087_odBoxOk 4
      ⟨1221, 1253, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_98 :
    pcp087_odBoxOk 4
      ⟨1253, 1285, 64, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_99 :
    pcp087_odBoxOk 4
      ⟨1285, 1349, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_100 :
    pcp087_odBoxOk 4
      ⟨1349, 1413, 64, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_101 :
    pcp087_odBoxOk 4
      ⟨1413, 1477, 64, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_102 :
    pcp087_odBoxOk 4
      ⟨1477, 1541, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_103 :
    pcp087_odBoxOk 4
      ⟨1541, 1605, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_104 :
    pcp087_odBoxOk 4
      ⟨1605, 1669, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_105 :
    pcp087_odBoxOk 4
      ⟨1669, 1733, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_106 :
    pcp087_odBoxOk 4
      ⟨1733, 1797, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_107 :
    pcp087_odBoxOk 4
      ⟨1797, 1861, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_108 :
    pcp087_odBoxOk 4
      ⟨1861, 1925, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_109 :
    pcp087_odBoxOk 4
      ⟨1925, 1989, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_110 :
    pcp087_odBoxOk 4
      ⟨1989, 2117, 64, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_111 :
    pcp087_odBoxOk 4
      ⟨2117, 2245, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_112 :
    pcp087_odBoxOk 4
      ⟨2245, 2373, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_113 :
    pcp087_odBoxOk 4
      ⟨2373, 2501, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_114 :
    pcp087_odBoxOk 4
      ⟨2501, 2629, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_115 :
    pcp087_odBoxOk 4
      ⟨2629, 2757, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_116 :
    pcp087_odBoxOk 4
      ⟨2757, 2885, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od4_s0_117 :
    pcp087_odBoxOk 4
      ⟨2885, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp087_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 9, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨192, 193, 32, 42, 14, 1, false⟩, ⟨386, 387, 64, 42, 12, 1, false⟩,
   ⟨387, 388, 64, 42, 13, 1, false⟩, ⟨388, 389, 64, 42, 13, 1, false⟩,
   ⟨389, 390, 64, 42, 13, 1, false⟩, ⟨390, 391, 64, 42, 13, 1, false⟩,
   ⟨391, 392, 64, 42, 13, 1, false⟩, ⟨392, 393, 64, 42, 13, 1, false⟩,
   ⟨393, 394, 64, 42, 12, 1, false⟩, ⟨394, 395, 64, 42, 11, 1, false⟩,
   ⟨395, 397, 64, 42, 13, 1, false⟩, ⟨397, 399, 64, 42, 11, 1, false⟩,
   ⟨399, 401, 64, 42, 11, 1, false⟩, ⟨401, 403, 64, 42, 10, 1, false⟩,
   ⟨403, 405, 64, 42, 10, 1, false⟩, ⟨405, 409, 64, 42, 11, 1, false⟩,
   ⟨409, 413, 64, 42, 10, 1, false⟩, ⟨413, 417, 64, 42, 9, 1, false⟩,
   ⟨417, 421, 64, 42, 9, 1, false⟩, ⟨421, 425, 64, 42, 9, 1, false⟩,
   ⟨425, 429, 64, 42, 9, 1, false⟩, ⟨429, 433, 64, 42, 8, 1, false⟩,
   ⟨433, 437, 64, 42, 8, 1, false⟩, ⟨437, 445, 64, 42, 10, 1, false⟩,
   ⟨445, 453, 64, 42, 9, 1, false⟩, ⟨453, 461, 64, 41, 9, 1, false⟩,
   ⟨461, 469, 64, 41, 8, 1, false⟩, ⟨469, 477, 64, 41, 8, 1, false⟩,
   ⟨477, 485, 64, 41, 7, 1, false⟩, ⟨485, 493, 64, 41, 7, 1, false⟩,
   ⟨493, 501, 64, 41, 7, 1, false⟩, ⟨501, 509, 64, 41, 7, 1, false⟩,
   ⟨509, 517, 64, 41, 7, 1, false⟩, ⟨517, 525, 64, 40, 7, 1, false⟩,
   ⟨525, 533, 64, 40, 7, 1, false⟩, ⟨533, 541, 64, 40, 7, 1, false⟩,
   ⟨541, 549, 64, 40, 7, 1, false⟩, ⟨549, 557, 64, 40, 7, 1, false⟩,
   ⟨557, 565, 64, 40, 7, 1, false⟩, ⟨565, 573, 64, 40, 7, 1, false⟩,
   ⟨573, 581, 64, 40, 7, 1, false⟩, ⟨581, 589, 64, 39, 7, 1, false⟩,
   ⟨589, 597, 64, 39, 7, 1, false⟩, ⟨597, 605, 64, 39, 7, 1, false⟩,
   ⟨605, 613, 64, 39, 7, 1, false⟩]
def pcp087_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨613, 621, 64, 39, 7, 1, false⟩, ⟨621, 629, 64, 39, 7, 1, false⟩,
   ⟨629, 637, 64, 39, 7, 1, false⟩, ⟨637, 645, 64, 39, 7, 1, false⟩,
   ⟨645, 653, 64, 38, 7, 1, false⟩, ⟨653, 661, 64, 38, 7, 1, false⟩,
   ⟨661, 669, 64, 38, 7, 1, false⟩, ⟨669, 677, 64, 38, 7, 1, false⟩,
   ⟨677, 685, 64, 38, 7, 1, false⟩, ⟨685, 693, 64, 38, 7, 1, false⟩,
   ⟨693, 701, 64, 38, 7, 1, false⟩, ⟨701, 709, 64, 38, 6, 1, false⟩,
   ⟨709, 717, 64, 37, 6, 1, false⟩, ⟨717, 725, 64, 37, 6, 1, false⟩,
   ⟨725, 733, 64, 37, 6, 1, false⟩, ⟨733, 741, 64, 37, 6, 1, false⟩,
   ⟨741, 757, 64, 37, 9, 1, false⟩, ⟨757, 773, 64, 37, 7, 1, false⟩,
   ⟨773, 789, 64, 36, 7, 1, false⟩, ⟨789, 805, 64, 36, 7, 1, false⟩,
   ⟨805, 821, 64, 36, 6, 1, false⟩, ⟨821, 837, 64, 36, 6, 1, false⟩,
   ⟨837, 853, 64, 35, 6, 1, false⟩, ⟨853, 869, 64, 35, 5, 1, false⟩,
   ⟨869, 885, 64, 35, 5, 1, false⟩, ⟨885, 901, 64, 35, 5, 1, false⟩,
   ⟨901, 917, 64, 34, 5, 1, false⟩, ⟨917, 933, 64, 34, 5, 1, false⟩,
   ⟨933, 965, 64, 34, 8, 1, false⟩, ⟨965, 997, 64, 33, 7, 1, false⟩,
   ⟨997, 1029, 64, 33, 6, 1, false⟩, ⟨1029, 1061, 64, 32, 5, 1, false⟩,
   ⟨1061, 1093, 64, 32, 5, 1, false⟩, ⟨1093, 1125, 64, 31, 5, 1, false⟩,
   ⟨1125, 1157, 64, 31, 5, 1, false⟩, ⟨1157, 1189, 64, 30, 5, 1, false⟩,
   ⟨1189, 1221, 64, 30, 5, 1, false⟩, ⟨1221, 1253, 64, 29, 5, 1, false⟩,
   ⟨1253, 1285, 64, 29, 4, 1, false⟩, ⟨1285, 1349, 64, 28, 7, 1, false⟩,
   ⟨1349, 1413, 64, 27, 6, 1, false⟩, ⟨1413, 1477, 64, 26, 5, 1, false⟩,
   ⟨1477, 1541, 64, 25, 6, 0, false⟩, ⟨1541, 1605, 64, 24, 5, 0, false⟩,
   ⟨1605, 1669, 64, 23, 5, 0, false⟩, ⟨1669, 1733, 64, 22, 5, 0, false⟩,
   ⟨1733, 1797, 64, 21, 5, 0, false⟩, ⟨1797, 1861, 64, 20, 4, 0, false⟩,
   ⟨1861, 1925, 64, 19, 4, 0, false⟩, ⟨1925, 1989, 64, 18, 4, 0, false⟩,
   ⟨1989, 2117, 64, 17, 6, 1, false⟩, ⟨2117, 2245, 64, 15, 6, 0, false⟩,
   ⟨2245, 2373, 64, 13, 5, 0, false⟩, ⟨2373, 2501, 64, 11, 5, 0, false⟩,
   ⟨2501, 2629, 64, 9, 5, 0, false⟩, ⟨2629, 2757, 64, 7, 4, 0, false⟩,
   ⟨2757, 2885, 64, 5, 4, 0, false⟩, ⟨2885, 3072, 64, 3, 3, 0, false⟩]
def pcp087_od4_s0_boxes : List OddFastBox :=
  pcp087_od4_s0_boxes_c0 ++ pcp087_od4_s0_boxes_c1
private theorem pcp087_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 4 48 1 3072 64
      613 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 4 48 1 3072 64
      40 8 (pcp087_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_59 <|
  hr
private theorem pcp087_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 4 48 1 3072 64
      613 64 pcp087_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od4_s0_117 <|
  checkOddSegFast_nil (by decide)
theorem pcp087_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 4 48 1 3072 64
      40 8 pcp087_od4_s0_boxes = true :=
  pcp087_od4_s0_ok_s0 <|
  pcp087_od4_s0_ok_last

theorem pcp087_od4_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 4
        40 8 3072 64) :=
  pcp087_oddSeg 4 40 8 (by decide) 3072 64 (by decide)
    pcp087_od4_s0_boxes rfl pcp087_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
