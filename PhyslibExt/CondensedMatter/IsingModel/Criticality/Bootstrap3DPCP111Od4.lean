/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP111Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[5277/4000,2113/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp111_od4_s0_0 :
    pcp111_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_1 :
    pcp111_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_2 :
    pcp111_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_3 :
    pcp111_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_4 :
    pcp111_odBoxOk 4
      ⟨43, 44, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_5 :
    pcp111_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_6 :
    pcp111_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_7 :
    pcp111_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_8 :
    pcp111_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_9 :
    pcp111_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_10 :
    pcp111_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_11 :
    pcp111_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_12 :
    pcp111_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_13 :
    pcp111_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_14 :
    pcp111_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_15 :
    pcp111_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_16 :
    pcp111_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_17 :
    pcp111_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_18 :
    pcp111_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_19 :
    pcp111_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_20 :
    pcp111_odBoxOk 4
      ⟨387, 388, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_21 :
    pcp111_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_22 :
    pcp111_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_23 :
    pcp111_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_24 :
    pcp111_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_25 :
    pcp111_odBoxOk 4
      ⟨392, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_26 :
    pcp111_odBoxOk 4
      ⟨393, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_27 :
    pcp111_odBoxOk 4
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_28 :
    pcp111_odBoxOk 4
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_29 :
    pcp111_odBoxOk 4
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_30 :
    pcp111_odBoxOk 4
      ⟨401, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_31 :
    pcp111_odBoxOk 4
      ⟨405, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_32 :
    pcp111_odBoxOk 4
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_33 :
    pcp111_odBoxOk 4
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_34 :
    pcp111_odBoxOk 4
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_35 :
    pcp111_odBoxOk 4
      ⟨421, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_36 :
    pcp111_odBoxOk 4
      ⟨425, 429, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_37 :
    pcp111_odBoxOk 4
      ⟨429, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_38 :
    pcp111_odBoxOk 4
      ⟨437, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_39 :
    pcp111_odBoxOk 4
      ⟨445, 453, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_40 :
    pcp111_odBoxOk 4
      ⟨453, 461, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_41 :
    pcp111_odBoxOk 4
      ⟨461, 469, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_42 :
    pcp111_odBoxOk 4
      ⟨469, 477, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_43 :
    pcp111_odBoxOk 4
      ⟨477, 485, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_44 :
    pcp111_odBoxOk 4
      ⟨485, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_45 :
    pcp111_odBoxOk 4
      ⟨493, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_46 :
    pcp111_odBoxOk 4
      ⟨501, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_47 :
    pcp111_odBoxOk 4
      ⟨509, 517, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_48 :
    pcp111_odBoxOk 4
      ⟨517, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_49 :
    pcp111_odBoxOk 4
      ⟨533, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_50 :
    pcp111_odBoxOk 4
      ⟨549, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_51 :
    pcp111_odBoxOk 4
      ⟨565, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_52 :
    pcp111_odBoxOk 4
      ⟨581, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_53 :
    pcp111_odBoxOk 4
      ⟨597, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_54 :
    pcp111_odBoxOk 4
      ⟨613, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_55 :
    pcp111_odBoxOk 4
      ⟨629, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_56 :
    pcp111_odBoxOk 4
      ⟨645, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_57 :
    pcp111_odBoxOk 4
      ⟨661, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_58 :
    pcp111_odBoxOk 4
      ⟨677, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_59 :
    pcp111_odBoxOk 4
      ⟨693, 709, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_60 :
    pcp111_odBoxOk 4
      ⟨709, 725, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_61 :
    pcp111_odBoxOk 4
      ⟨725, 741, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_62 :
    pcp111_odBoxOk 4
      ⟨741, 757, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_63 :
    pcp111_odBoxOk 4
      ⟨757, 773, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_64 :
    pcp111_odBoxOk 4
      ⟨773, 805, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_65 :
    pcp111_odBoxOk 4
      ⟨805, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_66 :
    pcp111_odBoxOk 4
      ⟨837, 869, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_67 :
    pcp111_odBoxOk 4
      ⟨869, 901, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_68 :
    pcp111_odBoxOk 4
      ⟨901, 933, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_69 :
    pcp111_odBoxOk 4
      ⟨933, 965, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_70 :
    pcp111_odBoxOk 4
      ⟨965, 997, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_71 :
    pcp111_odBoxOk 4
      ⟨997, 1029, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_72 :
    pcp111_odBoxOk 4
      ⟨1029, 1061, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_73 :
    pcp111_odBoxOk 4
      ⟨1061, 1093, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_74 :
    pcp111_odBoxOk 4
      ⟨1093, 1157, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_75 :
    pcp111_odBoxOk 4
      ⟨1157, 1221, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_76 :
    pcp111_odBoxOk 4
      ⟨1221, 1285, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_77 :
    pcp111_odBoxOk 4
      ⟨1285, 1349, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_78 :
    pcp111_odBoxOk 4
      ⟨1349, 1413, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_79 :
    pcp111_odBoxOk 4
      ⟨1413, 1477, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_80 :
    pcp111_odBoxOk 4
      ⟨1477, 1541, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_81 :
    pcp111_odBoxOk 4
      ⟨1541, 1605, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_82 :
    pcp111_odBoxOk 4
      ⟨1605, 1733, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_83 :
    pcp111_odBoxOk 4
      ⟨1733, 1861, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_84 :
    pcp111_odBoxOk 4
      ⟨1861, 1989, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_85 :
    pcp111_odBoxOk 4
      ⟨1989, 2117, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_86 :
    pcp111_odBoxOk 4
      ⟨2117, 2245, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_87 :
    pcp111_odBoxOk 4
      ⟨2245, 2373, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_88 :
    pcp111_odBoxOk 4
      ⟨2373, 2501, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_89 :
    pcp111_odBoxOk 4
      ⟨2501, 2629, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_90 :
    pcp111_odBoxOk 4
      ⟨2629, 2757, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_91 :
    pcp111_odBoxOk 4
      ⟨2757, 3013, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od4_s0_92 :
    pcp111_odBoxOk 4
      ⟨3013, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp111_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨80, 81, 16, 43, 13, 4, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨41, 42, 8, 43, 12, 4, true⟩,
   ⟨42, 43, 8, 43, 11, 1, true⟩, ⟨43, 44, 8, 43, 13, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩,
   ⟨92, 93, 16, 43, 11, 1, false⟩, ⟨186, 187, 32, 43, 10, 1, false⟩,
   ⟨187, 188, 32, 43, 10, 1, false⟩, ⟨188, 189, 32, 43, 10, 1, false⟩,
   ⟨189, 190, 32, 43, 11, 1, false⟩, ⟨190, 191, 32, 43, 12, 1, false⟩,
   ⟨382, 383, 64, 43, 11, 1, false⟩, ⟨383, 384, 64, 43, 11, 1, false⟩,
   ⟨384, 385, 64, 42, 12, 1, false⟩, ⟨385, 386, 64, 42, 13, 1, false⟩,
   ⟨386, 387, 64, 42, 13, 1, false⟩, ⟨387, 388, 64, 42, 14, 1, false⟩,
   ⟨388, 389, 64, 42, 14, 1, false⟩, ⟨389, 390, 64, 42, 13, 1, false⟩,
   ⟨390, 391, 64, 42, 12, 1, false⟩, ⟨391, 392, 64, 42, 11, 1, false⟩,
   ⟨392, 393, 64, 42, 11, 1, false⟩, ⟨393, 395, 64, 42, 12, 1, false⟩,
   ⟨395, 397, 64, 42, 11, 1, false⟩, ⟨397, 399, 64, 42, 10, 1, false⟩,
   ⟨399, 401, 64, 42, 10, 1, false⟩, ⟨401, 405, 64, 42, 12, 1, false⟩,
   ⟨405, 409, 64, 42, 10, 1, false⟩, ⟨409, 413, 64, 42, 9, 1, false⟩,
   ⟨413, 417, 64, 42, 9, 1, false⟩, ⟨417, 421, 64, 42, 9, 1, false⟩,
   ⟨421, 425, 64, 42, 8, 1, false⟩, ⟨425, 429, 64, 42, 8, 1, false⟩,
   ⟨429, 437, 64, 42, 10, 1, false⟩, ⟨437, 445, 64, 42, 9, 1, false⟩,
   ⟨445, 453, 64, 42, 8, 1, false⟩, ⟨453, 461, 64, 41, 8, 1, false⟩,
   ⟨461, 469, 64, 41, 7, 1, false⟩, ⟨469, 477, 64, 41, 7, 1, false⟩,
   ⟨477, 485, 64, 41, 7, 1, false⟩, ⟨485, 493, 64, 41, 7, 1, false⟩,
   ⟨493, 501, 64, 41, 7, 1, false⟩, ⟨501, 509, 64, 41, 7, 1, false⟩,
   ⟨509, 517, 64, 41, 6, 1, false⟩, ⟨517, 533, 64, 40, 9, 1, false⟩,
   ⟨533, 549, 64, 40, 8, 1, false⟩, ⟨549, 565, 64, 40, 7, 1, false⟩,
   ⟨565, 581, 64, 40, 7, 1, false⟩, ⟨581, 597, 64, 39, 7, 1, false⟩,
   ⟨597, 613, 64, 39, 7, 1, false⟩, ⟨613, 629, 64, 39, 7, 1, false⟩,
   ⟨629, 645, 64, 39, 6, 1, false⟩, ⟨645, 661, 64, 38, 6, 1, false⟩,
   ⟨661, 677, 64, 38, 6, 1, false⟩, ⟨677, 693, 64, 38, 6, 1, false⟩,
   ⟨693, 709, 64, 38, 5, 1, false⟩]
def pcp111_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨709, 725, 64, 37, 5, 1, false⟩, ⟨725, 741, 64, 37, 5, 1, false⟩,
   ⟨741, 757, 64, 37, 5, 1, false⟩, ⟨757, 773, 64, 37, 5, 1, false⟩,
   ⟨773, 805, 64, 36, 7, 1, false⟩, ⟨805, 837, 64, 36, 6, 1, false⟩,
   ⟨837, 869, 64, 35, 6, 1, false⟩, ⟨869, 901, 64, 35, 5, 1, false⟩,
   ⟨901, 933, 64, 34, 8, 0, false⟩, ⟨933, 965, 64, 34, 6, 0, false⟩,
   ⟨965, 997, 64, 33, 5, 0, false⟩, ⟨997, 1029, 64, 33, 5, 0, false⟩,
   ⟨1029, 1061, 64, 32, 5, 0, false⟩, ⟨1061, 1093, 64, 32, 5, 0, false⟩,
   ⟨1093, 1157, 64, 31, 6, 1, false⟩, ⟨1157, 1221, 64, 30, 6, 0, false⟩,
   ⟨1221, 1285, 64, 29, 5, 0, false⟩, ⟨1285, 1349, 64, 28, 5, 0, false⟩,
   ⟨1349, 1413, 64, 27, 5, 0, false⟩, ⟨1413, 1477, 64, 26, 4, 0, false⟩,
   ⟨1477, 1541, 64, 25, 4, 0, false⟩, ⟨1541, 1605, 64, 24, 4, 0, false⟩,
   ⟨1605, 1733, 64, 23, 7, 0, false⟩, ⟨1733, 1861, 64, 21, 5, 0, false⟩,
   ⟨1861, 1989, 64, 19, 5, 0, false⟩, ⟨1989, 2117, 64, 17, 5, 0, false⟩,
   ⟨2117, 2245, 64, 15, 4, 0, false⟩, ⟨2245, 2373, 64, 13, 4, 0, false⟩,
   ⟨2373, 2501, 64, 11, 4, 0, false⟩, ⟨2501, 2629, 64, 9, 4, 0, false⟩,
   ⟨2629, 2757, 64, 7, 4, 0, false⟩, ⟨2757, 3013, 64, 5, 5, 0, false⟩,
   ⟨3013, 3072, 64, 1, 1, 0, false⟩]
def pcp111_od4_s0_boxes : List OddFastBox :=
  pcp111_od4_s0_boxes_c0 ++ pcp111_od4_s0_boxes_c1
private theorem pcp111_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 4 48 1 3072 64
      709 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 4 48 1 3072 64
      80 16 (pcp111_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_59 <|
  hr
private theorem pcp111_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 4 48 1 3072 64
      709 64 pcp111_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od4_s0_92 <|
  checkOddSegFast_nil (by decide)
theorem pcp111_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 4 48 1 3072 64
      80 16 pcp111_od4_s0_boxes = true :=
  pcp111_od4_s0_ok_s0 <|
  pcp111_od4_s0_ok_last

theorem pcp111_od4_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 4
        80 16 3072 64) :=
  pcp111_oddSeg 4 80 16 (by decide) 3072 64 (by decide)
    pcp111_od4_s0_boxes rfl pcp111_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
