/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP129Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,2051/4000]x[103/80,1031/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp129_od4_s0_0 :
    pcp129_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_1 :
    pcp129_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_2 :
    pcp129_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_3 :
    pcp129_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_4 :
    pcp129_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_5 :
    pcp129_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_6 :
    pcp129_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_7 :
    pcp129_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_8 :
    pcp129_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_9 :
    pcp129_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_10 :
    pcp129_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_11 :
    pcp129_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_12 :
    pcp129_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_13 :
    pcp129_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_14 :
    pcp129_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_15 :
    pcp129_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_16 :
    pcp129_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_17 :
    pcp129_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_18 :
    pcp129_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_19 :
    pcp129_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_20 :
    pcp129_odBoxOk 4
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_21 :
    pcp129_odBoxOk 4
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_22 :
    pcp129_odBoxOk 4
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_23 :
    pcp129_odBoxOk 4
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_24 :
    pcp129_odBoxOk 4
      ⟨197, 199, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_25 :
    pcp129_odBoxOk 4
      ⟨199, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_26 :
    pcp129_odBoxOk 4
      ⟨201, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_27 :
    pcp129_odBoxOk 4
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_28 :
    pcp129_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_29 :
    pcp129_odBoxOk 4
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_30 :
    pcp129_odBoxOk 4
      ⟨209, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_31 :
    pcp129_odBoxOk 4
      ⟨213, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_32 :
    pcp129_odBoxOk 4
      ⟨217, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_33 :
    pcp129_odBoxOk 4
      ⟨221, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_34 :
    pcp129_odBoxOk 4
      ⟨225, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_35 :
    pcp129_odBoxOk 4
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_36 :
    pcp129_odBoxOk 4
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_37 :
    pcp129_odBoxOk 4
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_38 :
    pcp129_odBoxOk 4
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_39 :
    pcp129_odBoxOk 4
      ⟨245, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_40 :
    pcp129_odBoxOk 4
      ⟨253, 261, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_41 :
    pcp129_odBoxOk 4
      ⟨261, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_42 :
    pcp129_odBoxOk 4
      ⟨269, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_43 :
    pcp129_odBoxOk 4
      ⟨277, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_44 :
    pcp129_odBoxOk 4
      ⟨285, 293, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_45 :
    pcp129_odBoxOk 4
      ⟨293, 301, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_46 :
    pcp129_odBoxOk 4
      ⟨301, 309, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_47 :
    pcp129_odBoxOk 4
      ⟨309, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_48 :
    pcp129_odBoxOk 4
      ⟨317, 325, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_49 :
    pcp129_odBoxOk 4
      ⟨325, 333, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_50 :
    pcp129_odBoxOk 4
      ⟨333, 341, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_51 :
    pcp129_odBoxOk 4
      ⟨341, 349, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_52 :
    pcp129_odBoxOk 4
      ⟨349, 357, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_53 :
    pcp129_odBoxOk 4
      ⟨357, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_54 :
    pcp129_odBoxOk 4
      ⟨373, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_55 :
    pcp129_odBoxOk 4
      ⟨389, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_56 :
    pcp129_odBoxOk 4
      ⟨405, 421, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_57 :
    pcp129_odBoxOk 4
      ⟨421, 437, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_58 :
    pcp129_odBoxOk 4
      ⟨437, 453, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_59 :
    pcp129_odBoxOk 4
      ⟨453, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_60 :
    pcp129_odBoxOk 4
      ⟨469, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_61 :
    pcp129_odBoxOk 4
      ⟨485, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_62 :
    pcp129_odBoxOk 4
      ⟨501, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_63 :
    pcp129_odBoxOk 4
      ⟨517, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_64 :
    pcp129_odBoxOk 4
      ⟨533, 549, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_65 :
    pcp129_odBoxOk 4
      ⟨549, 581, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_66 :
    pcp129_odBoxOk 4
      ⟨581, 613, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_67 :
    pcp129_odBoxOk 4
      ⟨613, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_68 :
    pcp129_odBoxOk 4
      ⟨645, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_69 :
    pcp129_odBoxOk 4
      ⟨677, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_70 :
    pcp129_odBoxOk 4
      ⟨709, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_71 :
    pcp129_odBoxOk 4
      ⟨741, 773, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_72 :
    pcp129_odBoxOk 4
      ⟨773, 805, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_73 :
    pcp129_odBoxOk 4
      ⟨805, 837, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_74 :
    pcp129_odBoxOk 4
      ⟨837, 869, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_75 :
    pcp129_odBoxOk 4
      ⟨869, 901, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_76 :
    pcp129_odBoxOk 4
      ⟨901, 965, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_77 :
    pcp129_odBoxOk 4
      ⟨965, 1029, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_78 :
    pcp129_odBoxOk 4
      ⟨1029, 1093, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_79 :
    pcp129_odBoxOk 4
      ⟨1093, 1157, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_80 :
    pcp129_odBoxOk 4
      ⟨1157, 1221, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_81 :
    pcp129_odBoxOk 4
      ⟨1221, 1285, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_82 :
    pcp129_odBoxOk 4
      ⟨1285, 1349, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_83 :
    pcp129_odBoxOk 4
      ⟨1349, 1413, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_84 :
    pcp129_odBoxOk 4
      ⟨2826, 2949, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od4_s0_85 :
    pcp129_odBoxOk 4
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 85, 16, 43, 12, 4, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩, ⟨86, 87, 16, 43, 9, 1, true⟩,
   ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩, ⟨89, 90, 16, 43, 11, 1, false⟩,
   ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 13, 1, false⟩,
   ⟨184, 185, 32, 43, 10, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 12, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨192, 193, 32, 42, 12, 1, false⟩, ⟨193, 194, 32, 42, 11, 1, false⟩,
   ⟨194, 195, 32, 42, 11, 1, false⟩, ⟨195, 196, 32, 42, 11, 1, false⟩,
   ⟨196, 197, 32, 42, 10, 1, false⟩, ⟨197, 199, 32, 42, 13, 1, false⟩,
   ⟨199, 201, 32, 42, 11, 1, false⟩, ⟨201, 203, 32, 42, 10, 1, false⟩,
   ⟨203, 205, 32, 42, 9, 1, false⟩, ⟨205, 207, 32, 42, 9, 1, false⟩,
   ⟨207, 209, 32, 42, 9, 1, false⟩, ⟨209, 213, 32, 42, 11, 1, false⟩,
   ⟨213, 217, 32, 42, 9, 1, false⟩, ⟨217, 221, 32, 42, 9, 1, false⟩,
   ⟨221, 225, 32, 42, 8, 1, false⟩, ⟨225, 229, 32, 41, 8, 1, false⟩,
   ⟨229, 233, 32, 41, 7, 1, false⟩, ⟨233, 237, 32, 41, 7, 1, false⟩,
   ⟨237, 241, 32, 41, 7, 1, false⟩, ⟨241, 245, 32, 41, 7, 1, false⟩,
   ⟨245, 253, 32, 41, 10, 1, false⟩, ⟨253, 261, 32, 41, 8, 1, false⟩,
   ⟨261, 269, 32, 40, 7, 1, false⟩, ⟨269, 277, 32, 40, 7, 1, false⟩,
   ⟨277, 285, 32, 40, 7, 1, false⟩, ⟨285, 293, 32, 40, 7, 1, false⟩,
   ⟨293, 301, 32, 39, 6, 1, false⟩, ⟨301, 309, 32, 39, 6, 1, false⟩,
   ⟨309, 317, 32, 39, 6, 1, false⟩, ⟨317, 325, 32, 39, 6, 1, false⟩,
   ⟨325, 333, 32, 38, 5, 1, false⟩, ⟨333, 341, 32, 38, 5, 1, false⟩,
   ⟨341, 349, 32, 38, 5, 1, false⟩, ⟨349, 357, 32, 38, 5, 1, false⟩,
   ⟨357, 373, 32, 37, 8, 1, false⟩, ⟨373, 389, 32, 37, 7, 1, false⟩,
   ⟨389, 405, 32, 36, 6, 1, false⟩, ⟨405, 421, 32, 36, 6, 1, false⟩,
   ⟨421, 437, 32, 35, 7, 0, false⟩, ⟨437, 453, 32, 35, 6, 0, false⟩,
   ⟨453, 469, 32, 34, 5, 0, false⟩]
def pcp129_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨469, 485, 32, 34, 5, 0, false⟩, ⟨485, 501, 32, 33, 5, 0, false⟩,
   ⟨501, 517, 32, 33, 5, 0, false⟩, ⟨517, 533, 32, 32, 5, 0, false⟩,
   ⟨533, 549, 32, 32, 4, 0, false⟩, ⟨549, 581, 32, 31, 7, 1, false⟩,
   ⟨581, 613, 32, 30, 6, 0, false⟩, ⟨613, 645, 32, 29, 5, 0, false⟩,
   ⟨645, 677, 32, 28, 5, 0, false⟩, ⟨677, 709, 32, 27, 5, 0, false⟩,
   ⟨709, 741, 32, 26, 5, 0, false⟩, ⟨741, 773, 32, 25, 4, 0, false⟩,
   ⟨773, 805, 32, 24, 4, 0, false⟩, ⟨805, 837, 32, 23, 4, 0, false⟩,
   ⟨837, 869, 32, 22, 4, 0, false⟩, ⟨869, 901, 32, 21, 4, 0, false⟩,
   ⟨901, 965, 32, 20, 6, 0, false⟩, ⟨965, 1029, 32, 18, 5, 0, false⟩,
   ⟨1029, 1093, 32, 16, 5, 0, false⟩, ⟨1093, 1157, 32, 14, 5, 0, false⟩,
   ⟨1157, 1221, 32, 12, 5, 0, false⟩, ⟨1221, 1285, 32, 10, 4, 0, false⟩,
   ⟨1285, 1349, 32, 8, 4, 0, false⟩, ⟨1349, 1413, 32, 6, 4, 0, false⟩,
   ⟨2826, 2949, 64, 4, 3, 0, false⟩, ⟨2949, 3072, 64, 2, 2, 0, false⟩]
def pcp129_od4_s0_boxes : List OddFastBox :=
  pcp129_od4_s0_boxes_c0 ++ pcp129_od4_s0_boxes_c1
private theorem pcp129_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 4 48 1 3072 64
      469 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 4 48 1 3072 64
      80 16 (pcp129_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_59 <|
  hr
private theorem pcp129_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 4 48 1 3072 64
      469 32 pcp129_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od4_s0_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp129_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 4 48 1 3072 64
      80 16 pcp129_od4_s0_boxes = true :=
  pcp129_od4_s0_ok_s0 <|
  pcp129_od4_s0_ok_last

theorem pcp129_od4_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 4
        80 16 3072 64) :=
  pcp129_oddSeg 4 80 16 (by decide) 3072 64 (by decide)
    pcp129_od4_s0_boxes rfl pcp129_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
