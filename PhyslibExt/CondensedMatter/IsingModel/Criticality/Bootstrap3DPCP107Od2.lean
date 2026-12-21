/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP107Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[6/5,1209/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp107_od2_s0_0 :
    pcp107_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s0_1 :
    pcp107_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s0_2 :
    pcp107_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s0_3 :
    pcp107_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s0_4 :
    pcp107_odBoxOk 2
      ⟨408, 409, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s0_5 :
    pcp107_odBoxOk 2
      ⟨818, 819, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s0_6 :
    pcp107_odBoxOk 2
      ⟨1638, 1639, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp107_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 13, 4, true⟩, ⟨408, 409, 128, 45, 15, 1, true⟩,
   ⟨818, 819, 256, 51, 14, 4, true⟩, ⟨1638, 1639, 512, 51, 15, 4, true⟩]
theorem pcp107_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 2 48 1 1639 512 48 16 pcp107_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp107_od2_s0 :
    OnRect 2585 2592 6000 6045 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp107_alpha 48 1 2
        48 16 1639 512) :=
  pcp107_oddSeg 2 48 16 (by decide) 1639 512 (by decide)
    pcp107_od2_s0_boxes rfl pcp107_od2_s0_ok

theorem pcp107_od2_s1_0 :
    pcp107_odBoxOk 2
      ⟨1743, 1745, 512, 51, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_1 :
    pcp107_odBoxOk 2
      ⟨1745, 1749, 512, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_2 :
    pcp107_odBoxOk 2
      ⟨1749, 1757, 512, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_3 :
    pcp107_odBoxOk 2
      ⟨1757, 1773, 512, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_4 :
    pcp107_odBoxOk 2
      ⟨1773, 1789, 512, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_5 :
    pcp107_odBoxOk 2
      ⟨1789, 1821, 512, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_6 :
    pcp107_odBoxOk 2
      ⟨1821, 1837, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_7 :
    pcp107_odBoxOk 2
      ⟨1837, 1853, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_8 :
    pcp107_odBoxOk 2
      ⟨1853, 1869, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_9 :
    pcp107_odBoxOk 2
      ⟨1869, 1901, 512, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_10 :
    pcp107_odBoxOk 2
      ⟨1901, 1933, 512, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_11 :
    pcp107_odBoxOk 2
      ⟨1933, 1965, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_12 :
    pcp107_odBoxOk 2
      ⟨1965, 1997, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_13 :
    pcp107_odBoxOk 2
      ⟨1997, 2029, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_14 :
    pcp107_odBoxOk 2
      ⟨2029, 2061, 512, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_15 :
    pcp107_odBoxOk 2
      ⟨2061, 2093, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_16 :
    pcp107_odBoxOk 2
      ⟨2093, 2125, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_17 :
    pcp107_odBoxOk 2
      ⟨2125, 2157, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_18 :
    pcp107_odBoxOk 2
      ⟨2157, 2189, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_19 :
    pcp107_odBoxOk 2
      ⟨2189, 2221, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_20 :
    pcp107_odBoxOk 2
      ⟨2221, 2253, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_21 :
    pcp107_odBoxOk 2
      ⟨2253, 2285, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_22 :
    pcp107_odBoxOk 2
      ⟨2285, 2317, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_23 :
    pcp107_odBoxOk 2
      ⟨2317, 2349, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_24 :
    pcp107_odBoxOk 2
      ⟨2349, 2381, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_25 :
    pcp107_odBoxOk 2
      ⟨2381, 2413, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_26 :
    pcp107_odBoxOk 2
      ⟨2413, 2445, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_27 :
    pcp107_odBoxOk 2
      ⟨2445, 2477, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_28 :
    pcp107_odBoxOk 2
      ⟨2477, 2509, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_29 :
    pcp107_odBoxOk 2
      ⟨2509, 2541, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_30 :
    pcp107_odBoxOk 2
      ⟨2541, 2573, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_31 :
    pcp107_odBoxOk 2
      ⟨2573, 2605, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_32 :
    pcp107_odBoxOk 2
      ⟨2605, 2637, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_33 :
    pcp107_odBoxOk 2
      ⟨2637, 2669, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_34 :
    pcp107_odBoxOk 2
      ⟨2669, 2701, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_35 :
    pcp107_odBoxOk 2
      ⟨2701, 2733, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_36 :
    pcp107_odBoxOk 2
      ⟨2733, 2765, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_37 :
    pcp107_odBoxOk 2
      ⟨2765, 2797, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_38 :
    pcp107_odBoxOk 2
      ⟨2797, 2829, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_39 :
    pcp107_odBoxOk 2
      ⟨2829, 2861, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_40 :
    pcp107_odBoxOk 2
      ⟨2861, 2925, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_41 :
    pcp107_odBoxOk 2
      ⟨2925, 2989, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_42 :
    pcp107_odBoxOk 2
      ⟨2989, 3053, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_43 :
    pcp107_odBoxOk 2
      ⟨3053, 3117, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_44 :
    pcp107_odBoxOk 2
      ⟨3117, 3181, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_45 :
    pcp107_odBoxOk 2
      ⟨3181, 3245, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_46 :
    pcp107_odBoxOk 2
      ⟨3245, 3309, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_47 :
    pcp107_odBoxOk 2
      ⟨3309, 3373, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_48 :
    pcp107_odBoxOk 2
      ⟨3373, 3501, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_49 :
    pcp107_odBoxOk 2
      ⟨3501, 3629, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_50 :
    pcp107_odBoxOk 2
      ⟨3629, 3757, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_51 :
    pcp107_odBoxOk 2
      ⟨3757, 3885, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_52 :
    pcp107_odBoxOk 2
      ⟨3885, 4013, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_53 :
    pcp107_odBoxOk 2
      ⟨4013, 4141, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_54 :
    pcp107_odBoxOk 2
      ⟨4141, 4269, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_55 :
    pcp107_odBoxOk 2
      ⟨4269, 4397, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_56 :
    pcp107_odBoxOk 2
      ⟨4397, 4525, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_57 :
    pcp107_odBoxOk 2
      ⟨4525, 4653, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_58 :
    pcp107_odBoxOk 2
      ⟨4653, 4909, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_59 :
    pcp107_odBoxOk 2
      ⟨4909, 5165, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_60 :
    pcp107_odBoxOk 2
      ⟨5165, 5421, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_61 :
    pcp107_odBoxOk 2
      ⟨5421, 5677, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_62 :
    pcp107_odBoxOk 2
      ⟨5677, 5933, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_63 :
    pcp107_odBoxOk 2
      ⟨5933, 6189, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_64 :
    pcp107_odBoxOk 2
      ⟨6189, 6445, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_65 :
    pcp107_odBoxOk 2
      ⟨6445, 6701, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_66 :
    pcp107_odBoxOk 2
      ⟨6701, 6957, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_67 :
    pcp107_odBoxOk 2
      ⟨6957, 7213, 512, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_68 :
    pcp107_odBoxOk 2
      ⟨7213, 7469, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_69 :
    pcp107_odBoxOk 2
      ⟨7469, 7981, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_70 :
    pcp107_odBoxOk 2
      ⟨7981, 8493, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_71 :
    pcp107_odBoxOk 2
      ⟨8493, 9005, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_72 :
    pcp107_odBoxOk 2
      ⟨9005, 9517, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_73 :
    pcp107_odBoxOk 2
      ⟨9517, 10029, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_74 :
    pcp107_odBoxOk 2
      ⟨10029, 10541, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_75 :
    pcp107_odBoxOk 2
      ⟨10541, 11053, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_76 :
    pcp107_odBoxOk 2
      ⟨11053, 11565, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_77 :
    pcp107_odBoxOk 2
      ⟨11565, 12077, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_78 :
    pcp107_odBoxOk 2
      ⟨12077, 13101, 512, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_79 :
    pcp107_odBoxOk 2
      ⟨13101, 14125, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_80 :
    pcp107_odBoxOk 2
      ⟨14125, 15149, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_81 :
    pcp107_odBoxOk 2
      ⟨15149, 16173, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_82 :
    pcp107_odBoxOk 2
      ⟨16173, 17197, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_83 :
    pcp107_odBoxOk 2
      ⟨17197, 18221, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_84 :
    pcp107_odBoxOk 2
      ⟨18221, 19245, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_85 :
    pcp107_odBoxOk 2
      ⟨19245, 20269, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_86 :
    pcp107_odBoxOk 2
      ⟨20269, 21293, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_87 :
    pcp107_odBoxOk 2
      ⟨21293, 23341, 512, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od2_s1_88 :
    pcp107_odBoxOk 2
      ⟨23341, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp107_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1743, 1745, 512, 51, 15, 5, true⟩, ⟨1745, 1749, 512, 45, 14, 4, true⟩,
   ⟨1749, 1757, 512, 45, 16, 1, true⟩, ⟨1757, 1773, 512, 45, 15, 1, true⟩,
   ⟨1773, 1789, 512, 45, 12, 1, true⟩, ⟨1789, 1821, 512, 45, 13, 4, true⟩,
   ⟨1821, 1837, 512, 45, 11, 1, false⟩, ⟨1837, 1853, 512, 45, 11, 1, false⟩,
   ⟨1853, 1869, 512, 45, 10, 1, false⟩, ⟨1869, 1901, 512, 45, 12, 1, false⟩,
   ⟨1901, 1933, 512, 45, 11, 1, false⟩, ⟨1933, 1965, 512, 45, 10, 1, false⟩,
   ⟨1965, 1997, 512, 45, 10, 1, false⟩, ⟨1997, 2029, 512, 45, 10, 1, false⟩,
   ⟨2029, 2061, 512, 45, 10, 1, false⟩, ⟨2061, 2093, 512, 44, 10, 1, false⟩,
   ⟨2093, 2125, 512, 44, 10, 1, false⟩, ⟨2125, 2157, 512, 44, 10, 1, false⟩,
   ⟨2157, 2189, 512, 44, 10, 1, false⟩, ⟨2189, 2221, 512, 44, 10, 1, false⟩,
   ⟨2221, 2253, 512, 44, 10, 1, false⟩, ⟨2253, 2285, 512, 44, 10, 1, false⟩,
   ⟨2285, 2317, 512, 44, 10, 1, false⟩, ⟨2317, 2349, 512, 44, 10, 1, false⟩,
   ⟨2349, 2381, 512, 44, 10, 1, false⟩, ⟨2381, 2413, 512, 44, 10, 1, false⟩,
   ⟨2413, 2445, 512, 44, 11, 1, false⟩, ⟨2445, 2477, 512, 44, 11, 1, false⟩,
   ⟨2477, 2509, 512, 44, 11, 1, false⟩, ⟨2509, 2541, 512, 44, 11, 1, false⟩,
   ⟨2541, 2573, 512, 44, 11, 1, false⟩, ⟨2573, 2605, 512, 43, 11, 1, false⟩,
   ⟨2605, 2637, 512, 43, 11, 1, false⟩, ⟨2637, 2669, 512, 43, 11, 1, false⟩,
   ⟨2669, 2701, 512, 43, 11, 1, false⟩, ⟨2701, 2733, 512, 43, 10, 1, false⟩,
   ⟨2733, 2765, 512, 43, 10, 1, false⟩, ⟨2765, 2797, 512, 43, 9, 1, false⟩,
   ⟨2797, 2829, 512, 43, 9, 1, false⟩, ⟨2829, 2861, 512, 43, 9, 1, false⟩,
   ⟨2861, 2925, 512, 43, 10, 1, false⟩, ⟨2925, 2989, 512, 43, 9, 1, false⟩,
   ⟨2989, 3053, 512, 43, 9, 1, false⟩, ⟨3053, 3117, 512, 43, 8, 1, false⟩,
   ⟨3117, 3181, 512, 42, 8, 1, false⟩, ⟨3181, 3245, 512, 42, 7, 1, false⟩,
   ⟨3245, 3309, 512, 42, 7, 1, false⟩, ⟨3309, 3373, 512, 42, 7, 1, false⟩,
   ⟨3373, 3501, 512, 42, 9, 1, false⟩, ⟨3501, 3629, 512, 42, 8, 1, false⟩,
   ⟨3629, 3757, 512, 41, 7, 1, false⟩, ⟨3757, 3885, 512, 41, 7, 1, false⟩,
   ⟨3885, 4013, 512, 41, 7, 1, false⟩, ⟨4013, 4141, 512, 41, 6, 1, false⟩,
   ⟨4141, 4269, 512, 40, 6, 1, false⟩, ⟨4269, 4397, 512, 40, 6, 1, false⟩,
   ⟨4397, 4525, 512, 40, 5, 1, false⟩, ⟨4525, 4653, 512, 40, 5, 1, false⟩,
   ⟨4653, 4909, 512, 39, 9, 1, false⟩, ⟨4909, 5165, 512, 39, 7, 1, false⟩]
def pcp107_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨5165, 5421, 512, 38, 6, 1, false⟩, ⟨5421, 5677, 512, 38, 6, 1, false⟩,
   ⟨5677, 5933, 512, 37, 5, 1, false⟩, ⟨5933, 6189, 512, 37, 5, 1, false⟩,
   ⟨6189, 6445, 512, 36, 5, 1, false⟩, ⟨6445, 6701, 512, 36, 5, 1, false⟩,
   ⟨6701, 6957, 512, 35, 5, 1, false⟩, ⟨6957, 7213, 512, 35, 7, 0, false⟩,
   ⟨7213, 7469, 512, 34, 5, 0, false⟩, ⟨7469, 7981, 512, 34, 7, 1, false⟩,
   ⟨7981, 8493, 512, 33, 6, 1, false⟩, ⟨8493, 9005, 512, 32, 6, 0, false⟩,
   ⟨9005, 9517, 512, 31, 5, 0, false⟩, ⟨9517, 10029, 512, 30, 5, 0, false⟩,
   ⟨10029, 10541, 512, 29, 5, 0, false⟩, ⟨10541, 11053, 512, 28, 4, 0, false⟩,
   ⟨11053, 11565, 512, 27, 4, 0, false⟩, ⟨11565, 12077, 512, 26, 4, 0, false⟩,
   ⟨12077, 13101, 512, 25, 7, 1, false⟩, ⟨13101, 14125, 512, 23, 6, 0, false⟩,
   ⟨14125, 15149, 512, 21, 5, 0, false⟩, ⟨15149, 16173, 512, 19, 5, 0, false⟩,
   ⟨16173, 17197, 512, 17, 5, 0, false⟩, ⟨17197, 18221, 512, 15, 4, 0, false⟩,
   ⟨18221, 19245, 512, 13, 4, 0, false⟩, ⟨19245, 20269, 512, 11, 4, 0, false⟩,
   ⟨20269, 21293, 512, 9, 4, 0, false⟩, ⟨21293, 23341, 512, 7, 6, 0, false⟩,
   ⟨23341, 24576, 512, 3, 3, 0, false⟩]
def pcp107_od2_s1_boxes : List OddFastBox :=
  pcp107_od2_s1_boxes_c0 ++ pcp107_od2_s1_boxes_c1
private theorem pcp107_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 2 48 1 24576 512
      5165 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 2 48 1 24576 512
      1743 512 (pcp107_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_59 <|
  hr
private theorem pcp107_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 2 48 1 24576 512
      5165 512 pcp107_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od2_s1_88 <|
  checkOddSegFast_nil (by decide)
theorem pcp107_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 2 48 1 24576 512
      1743 512 pcp107_od2_s1_boxes = true :=
  pcp107_od2_s1_ok_s0 <|
  pcp107_od2_s1_ok_last

theorem pcp107_od2_s1 :
    OnRect 2585 2592 6000 6045 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp107_alpha 48 1 2
        1743 512 24576 512) :=
  pcp107_oddSeg 2 1743 512 (by decide) 24576 512 (by decide)
    pcp107_od2_s1_boxes rfl pcp107_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
