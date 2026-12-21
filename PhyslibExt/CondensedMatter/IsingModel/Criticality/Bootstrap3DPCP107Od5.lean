/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP107Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[6/5,1209/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp107_od5_s0_0 :
    pcp107_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_1 :
    pcp107_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_2 :
    pcp107_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_3 :
    pcp107_odBoxOk 5
      ⟨100, 101, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_4 :
    pcp107_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_5 :
    pcp107_odBoxOk 5
      ⟨203, 204, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_6 :
    pcp107_odBoxOk 5
      ⟨204, 205, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_7 :
    pcp107_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_8 :
    pcp107_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_9 :
    pcp107_odBoxOk 5
      ⟨824, 825, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od5_s0_10 :
    pcp107_odBoxOk 5
      ⟨1650, 1651, 256, 48, 15, 5, true⟩ = true := by
  decide +kernel
def pcp107_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 12, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 10, 1, true⟩,
   ⟨100, 101, 16, 42, 12, 1, true⟩, ⟨202, 203, 32, 42, 11, 1, true⟩,
   ⟨203, 204, 32, 42, 12, 1, true⟩, ⟨204, 205, 32, 42, 14, 1, true⟩,
   ⟨410, 411, 64, 42, 13, 1, true⟩, ⟨411, 412, 64, 42, 13, 4, true⟩,
   ⟨824, 825, 128, 42, 14, 4, true⟩, ⟨1650, 1651, 256, 48, 15, 5, true⟩]
theorem pcp107_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 5 48 1 1651 256 48 8 pcp107_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp107_od5_s0 :
    OnRect 2585 2592 6000 6045 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp107_alpha 48 1 5
        48 8 1651 256) :=
  pcp107_oddSeg 5 48 8 (by decide) 1651 256 (by decide)
    pcp107_od5_s0_boxes rfl pcp107_od5_s0_ok

theorem pcp107_od5_s1_0 :
    pcp107_odBoxOk 5
      ⟨1671, 1673, 256, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_1 :
    pcp107_odBoxOk 5
      ⟨1673, 1677, 256, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_2 :
    pcp107_odBoxOk 5
      ⟨1677, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_3 :
    pcp107_odBoxOk 5
      ⟨1681, 1685, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_4 :
    pcp107_odBoxOk 5
      ⟨1685, 1693, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_5 :
    pcp107_odBoxOk 5
      ⟨1693, 1701, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_6 :
    pcp107_odBoxOk 5
      ⟨1701, 1709, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_7 :
    pcp107_odBoxOk 5
      ⟨1709, 1717, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_8 :
    pcp107_odBoxOk 5
      ⟨1717, 1725, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_9 :
    pcp107_odBoxOk 5
      ⟨1725, 1741, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_10 :
    pcp107_odBoxOk 5
      ⟨1741, 1757, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_11 :
    pcp107_odBoxOk 5
      ⟨1757, 1773, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_12 :
    pcp107_odBoxOk 5
      ⟨1773, 1789, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_13 :
    pcp107_odBoxOk 5
      ⟨1789, 1805, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_14 :
    pcp107_odBoxOk 5
      ⟨1805, 1821, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_15 :
    pcp107_odBoxOk 5
      ⟨1821, 1837, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_16 :
    pcp107_odBoxOk 5
      ⟨1837, 1853, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_17 :
    pcp107_odBoxOk 5
      ⟨1853, 1869, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_18 :
    pcp107_odBoxOk 5
      ⟨1869, 1885, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_19 :
    pcp107_odBoxOk 5
      ⟨1885, 1901, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_20 :
    pcp107_odBoxOk 5
      ⟨1901, 1917, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_21 :
    pcp107_odBoxOk 5
      ⟨1917, 1949, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_22 :
    pcp107_odBoxOk 5
      ⟨1949, 1981, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_23 :
    pcp107_odBoxOk 5
      ⟨1981, 2013, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_24 :
    pcp107_odBoxOk 5
      ⟨2013, 2045, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_25 :
    pcp107_odBoxOk 5
      ⟨2045, 2077, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_26 :
    pcp107_odBoxOk 5
      ⟨2077, 2109, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_27 :
    pcp107_odBoxOk 5
      ⟨2109, 2141, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_28 :
    pcp107_odBoxOk 5
      ⟨2141, 2173, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_29 :
    pcp107_odBoxOk 5
      ⟨2173, 2205, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_30 :
    pcp107_odBoxOk 5
      ⟨2205, 2237, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_31 :
    pcp107_odBoxOk 5
      ⟨2237, 2269, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_32 :
    pcp107_odBoxOk 5
      ⟨2269, 2301, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_33 :
    pcp107_odBoxOk 5
      ⟨2301, 2333, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_34 :
    pcp107_odBoxOk 5
      ⟨2333, 2365, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_35 :
    pcp107_odBoxOk 5
      ⟨2365, 2397, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_36 :
    pcp107_odBoxOk 5
      ⟨2397, 2429, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_37 :
    pcp107_odBoxOk 5
      ⟨2429, 2461, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_38 :
    pcp107_odBoxOk 5
      ⟨2461, 2493, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_39 :
    pcp107_odBoxOk 5
      ⟨2493, 2525, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_40 :
    pcp107_odBoxOk 5
      ⟨2525, 2557, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_41 :
    pcp107_odBoxOk 5
      ⟨2557, 2589, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_42 :
    pcp107_odBoxOk 5
      ⟨2589, 2621, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_43 :
    pcp107_odBoxOk 5
      ⟨2621, 2653, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_44 :
    pcp107_odBoxOk 5
      ⟨2653, 2717, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_45 :
    pcp107_odBoxOk 5
      ⟨2717, 2781, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_46 :
    pcp107_odBoxOk 5
      ⟨2781, 2845, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_47 :
    pcp107_odBoxOk 5
      ⟨2845, 2909, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_48 :
    pcp107_odBoxOk 5
      ⟨2909, 2973, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_49 :
    pcp107_odBoxOk 5
      ⟨2973, 3037, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_50 :
    pcp107_odBoxOk 5
      ⟨3037, 3101, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_51 :
    pcp107_odBoxOk 5
      ⟨3101, 3165, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_52 :
    pcp107_odBoxOk 5
      ⟨3165, 3229, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_53 :
    pcp107_odBoxOk 5
      ⟨3229, 3293, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_54 :
    pcp107_odBoxOk 5
      ⟨3293, 3357, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_55 :
    pcp107_odBoxOk 5
      ⟨3357, 3485, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_56 :
    pcp107_odBoxOk 5
      ⟨3485, 3613, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_57 :
    pcp107_odBoxOk 5
      ⟨3613, 3741, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_58 :
    pcp107_odBoxOk 5
      ⟨3741, 3869, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_59 :
    pcp107_odBoxOk 5
      ⟨3869, 3997, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_60 :
    pcp107_odBoxOk 5
      ⟨3997, 4125, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_61 :
    pcp107_odBoxOk 5
      ⟨4125, 4253, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_62 :
    pcp107_odBoxOk 5
      ⟨4253, 4381, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_63 :
    pcp107_odBoxOk 5
      ⟨4381, 4509, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_64 :
    pcp107_odBoxOk 5
      ⟨4509, 4637, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_65 :
    pcp107_odBoxOk 5
      ⟨4637, 4765, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_66 :
    pcp107_odBoxOk 5
      ⟨4765, 5021, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_67 :
    pcp107_odBoxOk 5
      ⟨5021, 5277, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_68 :
    pcp107_odBoxOk 5
      ⟨5277, 5533, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_69 :
    pcp107_odBoxOk 5
      ⟨5533, 5789, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_70 :
    pcp107_odBoxOk 5
      ⟨5789, 6045, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_71 :
    pcp107_odBoxOk 5
      ⟨6045, 6301, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_72 :
    pcp107_odBoxOk 5
      ⟨6301, 6557, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_73 :
    pcp107_odBoxOk 5
      ⟨6557, 6813, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_74 :
    pcp107_odBoxOk 5
      ⟨6813, 7069, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_75 :
    pcp107_odBoxOk 5
      ⟨7069, 7325, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_76 :
    pcp107_odBoxOk 5
      ⟨7325, 7581, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_77 :
    pcp107_odBoxOk 5
      ⟨7581, 8093, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_78 :
    pcp107_odBoxOk 5
      ⟨8093, 8605, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_79 :
    pcp107_odBoxOk 5
      ⟨8605, 9117, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_80 :
    pcp107_odBoxOk 5
      ⟨9117, 9629, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_81 :
    pcp107_odBoxOk 5
      ⟨9629, 10141, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_82 :
    pcp107_odBoxOk 5
      ⟨10141, 10653, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_83 :
    pcp107_odBoxOk 5
      ⟨10653, 11165, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_84 :
    pcp107_odBoxOk 5
      ⟨11165, 11677, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od5_s1_85 :
    pcp107_odBoxOk 5
      ⟨11677, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp107_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨1671, 1673, 256, 42, 15, 2, false⟩, ⟨1673, 1677, 256, 42, 15, 2, false⟩,
   ⟨1677, 1681, 256, 42, 12, 1, false⟩, ⟨1681, 1685, 256, 42, 12, 1, false⟩,
   ⟨1685, 1693, 256, 42, 13, 1, false⟩, ⟨1693, 1701, 256, 42, 11, 1, false⟩,
   ⟨1701, 1709, 256, 42, 11, 1, false⟩, ⟨1709, 1717, 256, 42, 10, 1, false⟩,
   ⟨1717, 1725, 256, 42, 10, 1, false⟩, ⟨1725, 1741, 256, 42, 12, 1, false⟩,
   ⟨1741, 1757, 256, 42, 10, 1, false⟩, ⟨1757, 1773, 256, 42, 10, 1, false⟩,
   ⟨1773, 1789, 256, 42, 9, 1, false⟩, ⟨1789, 1805, 256, 42, 9, 1, false⟩,
   ⟨1805, 1821, 256, 41, 9, 1, false⟩, ⟨1821, 1837, 256, 41, 8, 1, false⟩,
   ⟨1837, 1853, 256, 41, 8, 1, false⟩, ⟨1853, 1869, 256, 41, 8, 1, false⟩,
   ⟨1869, 1885, 256, 41, 8, 1, false⟩, ⟨1885, 1901, 256, 41, 8, 1, false⟩,
   ⟨1901, 1917, 256, 41, 8, 1, false⟩, ⟨1917, 1949, 256, 41, 11, 1, false⟩,
   ⟨1949, 1981, 256, 41, 10, 1, false⟩, ⟨1981, 2013, 256, 41, 9, 1, false⟩,
   ⟨2013, 2045, 256, 41, 9, 1, false⟩, ⟨2045, 2077, 256, 41, 9, 1, false⟩,
   ⟨2077, 2109, 256, 40, 8, 1, false⟩, ⟨2109, 2141, 256, 40, 8, 1, false⟩,
   ⟨2141, 2173, 256, 40, 8, 1, false⟩, ⟨2173, 2205, 256, 40, 8, 1, false⟩,
   ⟨2205, 2237, 256, 40, 8, 1, false⟩, ⟨2237, 2269, 256, 40, 8, 1, false⟩,
   ⟨2269, 2301, 256, 40, 7, 1, false⟩, ⟨2301, 2333, 256, 40, 7, 1, false⟩,
   ⟨2333, 2365, 256, 39, 7, 1, false⟩, ⟨2365, 2397, 256, 39, 7, 1, false⟩,
   ⟨2397, 2429, 256, 39, 7, 1, false⟩, ⟨2429, 2461, 256, 39, 7, 1, false⟩,
   ⟨2461, 2493, 256, 39, 7, 1, false⟩, ⟨2493, 2525, 256, 39, 7, 1, false⟩,
   ⟨2525, 2557, 256, 39, 7, 1, false⟩, ⟨2557, 2589, 256, 39, 6, 1, false⟩,
   ⟨2589, 2621, 256, 38, 6, 1, false⟩, ⟨2621, 2653, 256, 38, 6, 1, false⟩,
   ⟨2653, 2717, 256, 38, 9, 1, false⟩, ⟨2717, 2781, 256, 38, 7, 1, false⟩,
   ⟨2781, 2845, 256, 38, 7, 1, false⟩, ⟨2845, 2909, 256, 37, 7, 1, false⟩,
   ⟨2909, 2973, 256, 37, 6, 1, false⟩, ⟨2973, 3037, 256, 37, 6, 1, false⟩,
   ⟨3037, 3101, 256, 37, 6, 1, false⟩, ⟨3101, 3165, 256, 36, 5, 1, false⟩,
   ⟨3165, 3229, 256, 36, 5, 1, false⟩, ⟨3229, 3293, 256, 36, 5, 1, false⟩,
   ⟨3293, 3357, 256, 36, 5, 1, false⟩, ⟨3357, 3485, 256, 35, 8, 1, false⟩,
   ⟨3485, 3613, 256, 35, 6, 1, false⟩, ⟨3613, 3741, 256, 34, 6, 1, false⟩,
   ⟨3741, 3869, 256, 34, 5, 1, false⟩, ⟨3869, 3997, 256, 33, 5, 1, false⟩]
def pcp107_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨3997, 4125, 256, 33, 5, 1, false⟩, ⟨4125, 4253, 256, 32, 5, 1, false⟩,
   ⟨4253, 4381, 256, 32, 6, 0, false⟩, ⟨4381, 4509, 256, 31, 5, 0, false⟩,
   ⟨4509, 4637, 256, 31, 5, 0, false⟩, ⟨4637, 4765, 256, 30, 5, 0, false⟩,
   ⟨4765, 5021, 256, 30, 6, 1, false⟩, ⟨5021, 5277, 256, 29, 6, 1, false⟩,
   ⟨5277, 5533, 256, 28, 6, 0, false⟩, ⟨5533, 5789, 256, 27, 5, 0, false⟩,
   ⟨5789, 6045, 256, 26, 5, 0, false⟩, ⟨6045, 6301, 256, 25, 5, 0, false⟩,
   ⟨6301, 6557, 256, 24, 4, 0, false⟩, ⟨6557, 6813, 256, 23, 4, 0, false⟩,
   ⟨6813, 7069, 256, 22, 4, 0, false⟩, ⟨7069, 7325, 256, 21, 4, 0, false⟩,
   ⟨7325, 7581, 256, 20, 4, 0, false⟩, ⟨7581, 8093, 256, 19, 6, 0, false⟩,
   ⟨8093, 8605, 256, 17, 5, 0, false⟩, ⟨8605, 9117, 256, 15, 5, 0, false⟩,
   ⟨9117, 9629, 256, 13, 5, 0, false⟩, ⟨9629, 10141, 256, 11, 5, 0, false⟩,
   ⟨10141, 10653, 256, 9, 4, 0, false⟩, ⟨10653, 11165, 256, 7, 4, 0, false⟩,
   ⟨11165, 11677, 256, 5, 4, 0, false⟩, ⟨11677, 12288, 256, 3, 3, 0, false⟩]
def pcp107_od5_s1_boxes : List OddFastBox :=
  pcp107_od5_s1_boxes_c0 ++ pcp107_od5_s1_boxes_c1
private theorem pcp107_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 5 48 1 12288 256
      3997 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 5 48 1 12288 256
      1671 256 (pcp107_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_59 <|
  hr
private theorem pcp107_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 5 48 1 12288 256
      3997 256 pcp107_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od5_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp107_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 5 48 1 12288 256
      1671 256 pcp107_od5_s1_boxes = true :=
  pcp107_od5_s1_ok_s0 <|
  pcp107_od5_s1_ok_last

theorem pcp107_od5_s1 :
    OnRect 2585 2592 6000 6045 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp107_alpha 48 1 5
        1671 256 12288 256) :=
  pcp107_oddSeg 5 1671 256 (by decide) 12288 256 (by decide)
    pcp107_od5_s1_boxes rfl pcp107_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
