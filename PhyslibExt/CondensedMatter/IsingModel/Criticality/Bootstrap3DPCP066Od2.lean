/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP066Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[123/100,1239/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp066_od2_s0_0 :
    pcp066_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s0_1 :
    pcp066_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s0_2 :
    pcp066_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s0_3 :
    pcp066_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s0_4 :
    pcp066_odBoxOk 2
      ⟨408, 409, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s0_5 :
    pcp066_odBoxOk 2
      ⟨818, 819, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s0_6 :
    pcp066_odBoxOk 2
      ⟨1638, 1639, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp066_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 13, 4, true⟩, ⟨408, 409, 128, 45, 16, 1, true⟩,
   ⟨818, 819, 256, 51, 14, 4, true⟩, ⟨1638, 1639, 512, 51, 15, 4, true⟩]
theorem pcp066_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 2 48 1 1639 512 48 16 pcp066_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp066_od2_s0 :
    OnRect 2585 2592 6150 6195 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp066_alpha 48 1 2
        48 16 1639 512) :=
  pcp066_oddSeg 2 48 16 (by decide) 1639 512 (by decide)
    pcp066_od2_s0_boxes rfl pcp066_od2_s0_ok

theorem pcp066_od2_s1_0 :
    pcp066_odBoxOk 2
      ⟨1751, 1753, 512, 51, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_1 :
    pcp066_odBoxOk 2
      ⟨1753, 1757, 512, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_2 :
    pcp066_odBoxOk 2
      ⟨1757, 1765, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_3 :
    pcp066_odBoxOk 2
      ⟨1765, 1781, 512, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_4 :
    pcp066_odBoxOk 2
      ⟨1781, 1813, 512, 45, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_5 :
    pcp066_odBoxOk 2
      ⟨1813, 1829, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_6 :
    pcp066_odBoxOk 2
      ⟨1829, 1845, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_7 :
    pcp066_odBoxOk 2
      ⟨1845, 1861, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_8 :
    pcp066_odBoxOk 2
      ⟨1861, 1893, 512, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_9 :
    pcp066_odBoxOk 2
      ⟨1893, 1925, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_10 :
    pcp066_odBoxOk 2
      ⟨1925, 1957, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_11 :
    pcp066_odBoxOk 2
      ⟨1957, 1989, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_12 :
    pcp066_odBoxOk 2
      ⟨1989, 2021, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_13 :
    pcp066_odBoxOk 2
      ⟨2021, 2053, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_14 :
    pcp066_odBoxOk 2
      ⟨2053, 2085, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_15 :
    pcp066_odBoxOk 2
      ⟨2085, 2117, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_16 :
    pcp066_odBoxOk 2
      ⟨2117, 2149, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_17 :
    pcp066_odBoxOk 2
      ⟨2149, 2181, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_18 :
    pcp066_odBoxOk 2
      ⟨2181, 2213, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_19 :
    pcp066_odBoxOk 2
      ⟨2213, 2245, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_20 :
    pcp066_odBoxOk 2
      ⟨2245, 2277, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_21 :
    pcp066_odBoxOk 2
      ⟨2277, 2309, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_22 :
    pcp066_odBoxOk 2
      ⟨2309, 2341, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_23 :
    pcp066_odBoxOk 2
      ⟨2341, 2373, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_24 :
    pcp066_odBoxOk 2
      ⟨2373, 2405, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_25 :
    pcp066_odBoxOk 2
      ⟨2405, 2437, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_26 :
    pcp066_odBoxOk 2
      ⟨2437, 2469, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_27 :
    pcp066_odBoxOk 2
      ⟨2469, 2501, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_28 :
    pcp066_odBoxOk 2
      ⟨2501, 2533, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_29 :
    pcp066_odBoxOk 2
      ⟨2533, 2549, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_30 :
    pcp066_odBoxOk 2
      ⟨2549, 2565, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_31 :
    pcp066_odBoxOk 2
      ⟨2565, 2581, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_32 :
    pcp066_odBoxOk 2
      ⟨2581, 2597, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_33 :
    pcp066_odBoxOk 2
      ⟨2597, 2613, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_34 :
    pcp066_odBoxOk 2
      ⟨2613, 2629, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_35 :
    pcp066_odBoxOk 2
      ⟨2629, 2645, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_36 :
    pcp066_odBoxOk 2
      ⟨2645, 2661, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_37 :
    pcp066_odBoxOk 2
      ⟨2661, 2677, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_38 :
    pcp066_odBoxOk 2
      ⟨2677, 2693, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_39 :
    pcp066_odBoxOk 2
      ⟨2693, 2709, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_40 :
    pcp066_odBoxOk 2
      ⟨2709, 2741, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_41 :
    pcp066_odBoxOk 2
      ⟨2741, 2773, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_42 :
    pcp066_odBoxOk 2
      ⟨2773, 2805, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_43 :
    pcp066_odBoxOk 2
      ⟨2805, 2837, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_44 :
    pcp066_odBoxOk 2
      ⟨2837, 2869, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_45 :
    pcp066_odBoxOk 2
      ⟨2869, 2901, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_46 :
    pcp066_odBoxOk 2
      ⟨2901, 2965, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_47 :
    pcp066_odBoxOk 2
      ⟨2965, 3029, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_48 :
    pcp066_odBoxOk 2
      ⟨3029, 3093, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_49 :
    pcp066_odBoxOk 2
      ⟨3093, 3157, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_50 :
    pcp066_odBoxOk 2
      ⟨3157, 3221, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_51 :
    pcp066_odBoxOk 2
      ⟨3221, 3285, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_52 :
    pcp066_odBoxOk 2
      ⟨3285, 3349, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_53 :
    pcp066_odBoxOk 2
      ⟨3349, 3413, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_54 :
    pcp066_odBoxOk 2
      ⟨3413, 3541, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_55 :
    pcp066_odBoxOk 2
      ⟨3541, 3669, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_56 :
    pcp066_odBoxOk 2
      ⟨3669, 3797, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_57 :
    pcp066_odBoxOk 2
      ⟨3797, 3925, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_58 :
    pcp066_odBoxOk 2
      ⟨3925, 4053, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_59 :
    pcp066_odBoxOk 2
      ⟨4053, 4181, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_60 :
    pcp066_odBoxOk 2
      ⟨4181, 4309, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_61 :
    pcp066_odBoxOk 2
      ⟨4309, 4437, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_62 :
    pcp066_odBoxOk 2
      ⟨4437, 4565, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_63 :
    pcp066_odBoxOk 2
      ⟨4565, 4693, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_64 :
    pcp066_odBoxOk 2
      ⟨4693, 4821, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_65 :
    pcp066_odBoxOk 2
      ⟨4821, 5077, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_66 :
    pcp066_odBoxOk 2
      ⟨5077, 5333, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_67 :
    pcp066_odBoxOk 2
      ⟨5333, 5589, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_68 :
    pcp066_odBoxOk 2
      ⟨5589, 5845, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_69 :
    pcp066_odBoxOk 2
      ⟨5845, 6101, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_70 :
    pcp066_odBoxOk 2
      ⟨6101, 6357, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_71 :
    pcp066_odBoxOk 2
      ⟨6357, 6613, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_72 :
    pcp066_odBoxOk 2
      ⟨6613, 6869, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_73 :
    pcp066_odBoxOk 2
      ⟨6869, 7125, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_74 :
    pcp066_odBoxOk 2
      ⟨7125, 7381, 512, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_75 :
    pcp066_odBoxOk 2
      ⟨7381, 7637, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_76 :
    pcp066_odBoxOk 2
      ⟨7637, 8149, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_77 :
    pcp066_odBoxOk 2
      ⟨8149, 8661, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_78 :
    pcp066_odBoxOk 2
      ⟨8661, 9173, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_79 :
    pcp066_odBoxOk 2
      ⟨9173, 9685, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_80 :
    pcp066_odBoxOk 2
      ⟨9685, 10197, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_81 :
    pcp066_odBoxOk 2
      ⟨10197, 10709, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_82 :
    pcp066_odBoxOk 2
      ⟨10709, 11221, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_83 :
    pcp066_odBoxOk 2
      ⟨11221, 11733, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_84 :
    pcp066_odBoxOk 2
      ⟨11733, 12245, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_85 :
    pcp066_odBoxOk 2
      ⟨12245, 13269, 512, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_86 :
    pcp066_odBoxOk 2
      ⟨13269, 14293, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_87 :
    pcp066_odBoxOk 2
      ⟨14293, 15317, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_88 :
    pcp066_odBoxOk 2
      ⟨15317, 16341, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_89 :
    pcp066_odBoxOk 2
      ⟨16341, 17365, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_90 :
    pcp066_odBoxOk 2
      ⟨17365, 18389, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_91 :
    pcp066_odBoxOk 2
      ⟨18389, 19413, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_92 :
    pcp066_odBoxOk 2
      ⟨19413, 20437, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_93 :
    pcp066_odBoxOk 2
      ⟨20437, 21461, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_94 :
    pcp066_odBoxOk 2
      ⟨21461, 23509, 512, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp066_od2_s1_95 :
    pcp066_odBoxOk 2
      ⟨23509, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp066_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1751, 1753, 512, 51, 14, 1, true⟩, ⟨1753, 1757, 512, 45, 14, 1, true⟩,
   ⟨1757, 1765, 512, 45, 13, 1, true⟩, ⟨1765, 1781, 512, 45, 13, 1, true⟩,
   ⟨1781, 1813, 512, 45, 14, 5, true⟩, ⟨1813, 1829, 512, 45, 11, 1, false⟩,
   ⟨1829, 1845, 512, 45, 11, 1, false⟩, ⟨1845, 1861, 512, 45, 11, 1, false⟩,
   ⟨1861, 1893, 512, 45, 13, 1, false⟩, ⟨1893, 1925, 512, 45, 11, 1, false⟩,
   ⟨1925, 1957, 512, 45, 11, 1, false⟩, ⟨1957, 1989, 512, 45, 10, 1, false⟩,
   ⟨1989, 2021, 512, 45, 10, 1, false⟩, ⟨2021, 2053, 512, 45, 10, 1, false⟩,
   ⟨2053, 2085, 512, 44, 10, 1, false⟩, ⟨2085, 2117, 512, 44, 10, 1, false⟩,
   ⟨2117, 2149, 512, 44, 10, 1, false⟩, ⟨2149, 2181, 512, 44, 10, 1, false⟩,
   ⟨2181, 2213, 512, 44, 10, 1, false⟩, ⟨2213, 2245, 512, 44, 10, 1, false⟩,
   ⟨2245, 2277, 512, 44, 10, 1, false⟩, ⟨2277, 2309, 512, 44, 10, 1, false⟩,
   ⟨2309, 2341, 512, 44, 10, 1, false⟩, ⟨2341, 2373, 512, 44, 10, 1, false⟩,
   ⟨2373, 2405, 512, 44, 10, 1, false⟩, ⟨2405, 2437, 512, 44, 11, 1, false⟩,
   ⟨2437, 2469, 512, 44, 11, 1, false⟩, ⟨2469, 2501, 512, 44, 11, 1, false⟩,
   ⟨2501, 2533, 512, 44, 13, 1, false⟩, ⟨2533, 2549, 512, 44, 11, 1, false⟩,
   ⟨2549, 2565, 512, 44, 11, 1, false⟩, ⟨2565, 2581, 512, 43, 11, 1, false⟩,
   ⟨2581, 2597, 512, 43, 12, 1, false⟩, ⟨2597, 2613, 512, 43, 12, 1, false⟩,
   ⟨2613, 2629, 512, 43, 12, 1, false⟩, ⟨2629, 2645, 512, 43, 12, 1, false⟩,
   ⟨2645, 2661, 512, 43, 12, 1, false⟩, ⟨2661, 2677, 512, 43, 11, 1, false⟩,
   ⟨2677, 2693, 512, 43, 11, 1, false⟩, ⟨2693, 2709, 512, 43, 11, 1, false⟩,
   ⟨2709, 2741, 512, 43, 13, 1, false⟩, ⟨2741, 2773, 512, 43, 11, 1, false⟩,
   ⟨2773, 2805, 512, 43, 10, 1, false⟩, ⟨2805, 2837, 512, 43, 10, 1, false⟩,
   ⟨2837, 2869, 512, 43, 9, 1, false⟩, ⟨2869, 2901, 512, 43, 9, 1, false⟩,
   ⟨2901, 2965, 512, 43, 11, 1, false⟩, ⟨2965, 3029, 512, 43, 9, 1, false⟩,
   ⟨3029, 3093, 512, 43, 9, 1, false⟩, ⟨3093, 3157, 512, 42, 8, 1, false⟩,
   ⟨3157, 3221, 512, 42, 8, 1, false⟩, ⟨3221, 3285, 512, 42, 7, 1, false⟩,
   ⟨3285, 3349, 512, 42, 7, 1, false⟩, ⟨3349, 3413, 512, 42, 7, 1, false⟩,
   ⟨3413, 3541, 512, 42, 9, 1, false⟩, ⟨3541, 3669, 512, 42, 8, 1, false⟩,
   ⟨3669, 3797, 512, 41, 7, 1, false⟩, ⟨3797, 3925, 512, 41, 7, 1, false⟩,
   ⟨3925, 4053, 512, 41, 7, 1, false⟩, ⟨4053, 4181, 512, 41, 6, 1, false⟩]
def pcp066_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨4181, 4309, 512, 40, 6, 1, false⟩, ⟨4309, 4437, 512, 40, 6, 1, false⟩,
   ⟨4437, 4565, 512, 40, 5, 1, false⟩, ⟨4565, 4693, 512, 40, 5, 1, false⟩,
   ⟨4693, 4821, 512, 39, 5, 1, false⟩, ⟨4821, 5077, 512, 39, 7, 1, false⟩,
   ⟨5077, 5333, 512, 39, 7, 1, false⟩, ⟨5333, 5589, 512, 38, 6, 1, false⟩,
   ⟨5589, 5845, 512, 38, 6, 1, false⟩, ⟨5845, 6101, 512, 37, 5, 1, false⟩,
   ⟨6101, 6357, 512, 37, 5, 1, false⟩, ⟨6357, 6613, 512, 36, 5, 1, false⟩,
   ⟨6613, 6869, 512, 36, 5, 1, false⟩, ⟨6869, 7125, 512, 35, 5, 1, false⟩,
   ⟨7125, 7381, 512, 35, 6, 0, false⟩, ⟨7381, 7637, 512, 34, 5, 0, false⟩,
   ⟨7637, 8149, 512, 34, 6, 1, false⟩, ⟨8149, 8661, 512, 33, 6, 1, false⟩,
   ⟨8661, 9173, 512, 32, 6, 0, false⟩, ⟨9173, 9685, 512, 31, 5, 0, false⟩,
   ⟨9685, 10197, 512, 30, 5, 0, false⟩, ⟨10197, 10709, 512, 29, 5, 0, false⟩,
   ⟨10709, 11221, 512, 28, 4, 0, false⟩, ⟨11221, 11733, 512, 27, 4, 0, false⟩,
   ⟨11733, 12245, 512, 26, 4, 0, false⟩, ⟨12245, 13269, 512, 25, 7, 1, false⟩,
   ⟨13269, 14293, 512, 23, 6, 0, false⟩, ⟨14293, 15317, 512, 21, 5, 0, false⟩,
   ⟨15317, 16341, 512, 19, 5, 0, false⟩, ⟨16341, 17365, 512, 17, 5, 0, false⟩,
   ⟨17365, 18389, 512, 15, 4, 0, false⟩, ⟨18389, 19413, 512, 13, 4, 0, false⟩,
   ⟨19413, 20437, 512, 11, 4, 0, false⟩, ⟨20437, 21461, 512, 9, 4, 0, false⟩,
   ⟨21461, 23509, 512, 7, 6, 0, false⟩, ⟨23509, 24576, 512, 3, 3, 0, false⟩]
def pcp066_od2_s1_boxes : List OddFastBox :=
  pcp066_od2_s1_boxes_c0 ++ pcp066_od2_s1_boxes_c1
private theorem pcp066_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 2 48 1 24576 512
      4181 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 2 48 1 24576 512
      1751 512 (pcp066_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_59 <|
  hr
private theorem pcp066_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 2 48 1 24576 512
      4181 512 pcp066_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp066_od2_s1_95 <|
  checkOddSegFast_nil (by decide)
theorem pcp066_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp066_pPos pcp066_pNeg pcp066_pPosCol pcp066_pNegCol
      2585 2592 6150 6195 5000 2 48 1 24576 512
      1751 512 pcp066_od2_s1_boxes = true :=
  pcp066_od2_s1_ok_s0 <|
  pcp066_od2_s1_ok_last

theorem pcp066_od2_s1 :
    OnRect 2585 2592 6150 6195 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp066_alpha 48 1 2
        1751 512 24576 512) :=
  pcp066_oddSeg 2 1751 512 (by decide) 24576 512 (by decide)
    pcp066_od2_s1_boxes rfl pcp066_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
