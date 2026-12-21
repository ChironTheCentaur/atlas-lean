/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP101Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp101_od4_s0_0 :
    pcp101_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_1 :
    pcp101_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_2 :
    pcp101_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_3 :
    pcp101_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_4 :
    pcp101_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_5 :
    pcp101_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_6 :
    pcp101_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_7 :
    pcp101_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_8 :
    pcp101_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_9 :
    pcp101_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_10 :
    pcp101_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_11 :
    pcp101_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_12 :
    pcp101_odBoxOk 4
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_13 :
    pcp101_odBoxOk 4
      ⟨377, 378, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_14 :
    pcp101_odBoxOk 4
      ⟨756, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s0_15 :
    pcp101_odBoxOk 4
      ⟨1514, 1515, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp101_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨376, 377, 64, 43, 11, 1, false⟩, ⟨377, 378, 64, 43, 12, 1, false⟩,
   ⟨756, 757, 128, 43, 13, 1, false⟩, ⟨1514, 1515, 256, 49, 15, 1, false⟩]
theorem pcp101_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 4 48 1 1515 256 40 8 pcp101_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od4_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 4
        40 8 1515 256) :=
  pcp101_oddSeg 4 40 8 (by decide) 1515 256 (by decide)
    pcp101_od4_s0_boxes rfl pcp101_od4_s0_ok

theorem pcp101_od4_s1_0 :
    pcp101_odBoxOk 4
      ⟨1595, 1597, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_1 :
    pcp101_odBoxOk 4
      ⟨1597, 1601, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_2 :
    pcp101_odBoxOk 4
      ⟨1601, 1609, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_3 :
    pcp101_odBoxOk 4
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_4 :
    pcp101_odBoxOk 4
      ⟨1617, 1625, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_5 :
    pcp101_odBoxOk 4
      ⟨1625, 1641, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_6 :
    pcp101_odBoxOk 4
      ⟨1641, 1657, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_7 :
    pcp101_odBoxOk 4
      ⟨1657, 1673, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_8 :
    pcp101_odBoxOk 4
      ⟨1673, 1689, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_9 :
    pcp101_odBoxOk 4
      ⟨1689, 1705, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_10 :
    pcp101_odBoxOk 4
      ⟨1705, 1721, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_11 :
    pcp101_odBoxOk 4
      ⟨1721, 1737, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_12 :
    pcp101_odBoxOk 4
      ⟨1737, 1753, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_13 :
    pcp101_odBoxOk 4
      ⟨1753, 1785, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_14 :
    pcp101_odBoxOk 4
      ⟨1785, 1817, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_15 :
    pcp101_odBoxOk 4
      ⟨1817, 1849, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_16 :
    pcp101_odBoxOk 4
      ⟨1849, 1881, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_17 :
    pcp101_odBoxOk 4
      ⟨1881, 1913, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_18 :
    pcp101_odBoxOk 4
      ⟨1913, 1945, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_19 :
    pcp101_odBoxOk 4
      ⟨1945, 1977, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_20 :
    pcp101_odBoxOk 4
      ⟨1977, 2009, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_21 :
    pcp101_odBoxOk 4
      ⟨2009, 2041, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_22 :
    pcp101_odBoxOk 4
      ⟨2041, 2073, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_23 :
    pcp101_odBoxOk 4
      ⟨2073, 2105, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_24 :
    pcp101_odBoxOk 4
      ⟨2105, 2137, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_25 :
    pcp101_odBoxOk 4
      ⟨2137, 2169, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_26 :
    pcp101_odBoxOk 4
      ⟨2169, 2201, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_27 :
    pcp101_odBoxOk 4
      ⟨2201, 2233, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_28 :
    pcp101_odBoxOk 4
      ⟨2233, 2265, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_29 :
    pcp101_odBoxOk 4
      ⟨2265, 2297, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_30 :
    pcp101_odBoxOk 4
      ⟨2297, 2329, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_31 :
    pcp101_odBoxOk 4
      ⟨2329, 2361, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_32 :
    pcp101_odBoxOk 4
      ⟨2361, 2393, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_33 :
    pcp101_odBoxOk 4
      ⟨2393, 2425, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_34 :
    pcp101_odBoxOk 4
      ⟨2425, 2457, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_35 :
    pcp101_odBoxOk 4
      ⟨2457, 2489, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_36 :
    pcp101_odBoxOk 4
      ⟨2489, 2521, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_37 :
    pcp101_odBoxOk 4
      ⟨2521, 2553, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_38 :
    pcp101_odBoxOk 4
      ⟨2553, 2585, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_39 :
    pcp101_odBoxOk 4
      ⟨2585, 2617, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_40 :
    pcp101_odBoxOk 4
      ⟨2617, 2649, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_41 :
    pcp101_odBoxOk 4
      ⟨2649, 2681, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_42 :
    pcp101_odBoxOk 4
      ⟨2681, 2713, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_43 :
    pcp101_odBoxOk 4
      ⟨2713, 2777, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_44 :
    pcp101_odBoxOk 4
      ⟨2777, 2841, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_45 :
    pcp101_odBoxOk 4
      ⟨2841, 2905, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_46 :
    pcp101_odBoxOk 4
      ⟨2905, 2969, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_47 :
    pcp101_odBoxOk 4
      ⟨2969, 3033, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_48 :
    pcp101_odBoxOk 4
      ⟨3033, 3097, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_49 :
    pcp101_odBoxOk 4
      ⟨3097, 3161, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_50 :
    pcp101_odBoxOk 4
      ⟨3161, 3225, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_51 :
    pcp101_odBoxOk 4
      ⟨3225, 3289, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_52 :
    pcp101_odBoxOk 4
      ⟨3289, 3353, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_53 :
    pcp101_odBoxOk 4
      ⟨3353, 3417, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_54 :
    pcp101_odBoxOk 4
      ⟨3417, 3481, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_55 :
    pcp101_odBoxOk 4
      ⟨3481, 3545, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_56 :
    pcp101_odBoxOk 4
      ⟨3545, 3609, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_57 :
    pcp101_odBoxOk 4
      ⟨3609, 3673, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_58 :
    pcp101_odBoxOk 4
      ⟨3673, 3737, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_59 :
    pcp101_odBoxOk 4
      ⟨3737, 3801, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_60 :
    pcp101_odBoxOk 4
      ⟨3801, 3929, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_61 :
    pcp101_odBoxOk 4
      ⟨3929, 4057, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_62 :
    pcp101_odBoxOk 4
      ⟨4057, 4185, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_63 :
    pcp101_odBoxOk 4
      ⟨4185, 4313, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_64 :
    pcp101_odBoxOk 4
      ⟨4313, 4441, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_65 :
    pcp101_odBoxOk 4
      ⟨4441, 4569, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_66 :
    pcp101_odBoxOk 4
      ⟨4569, 4697, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_67 :
    pcp101_odBoxOk 4
      ⟨4697, 4825, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_68 :
    pcp101_odBoxOk 4
      ⟨4825, 4953, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_69 :
    pcp101_odBoxOk 4
      ⟨4953, 5081, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_70 :
    pcp101_odBoxOk 4
      ⟨5081, 5209, 256, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_71 :
    pcp101_odBoxOk 4
      ⟨5209, 5337, 256, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_72 :
    pcp101_odBoxOk 4
      ⟨5337, 5465, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_73 :
    pcp101_odBoxOk 4
      ⟨5465, 5721, 256, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_74 :
    pcp101_odBoxOk 4
      ⟨5721, 5977, 256, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_75 :
    pcp101_odBoxOk 4
      ⟨5977, 6233, 256, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_76 :
    pcp101_odBoxOk 4
      ⟨6233, 6489, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_77 :
    pcp101_odBoxOk 4
      ⟨6489, 6745, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_78 :
    pcp101_odBoxOk 4
      ⟨6745, 7001, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_79 :
    pcp101_odBoxOk 4
      ⟨7001, 7257, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_80 :
    pcp101_odBoxOk 4
      ⟨7257, 7513, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_81 :
    pcp101_odBoxOk 4
      ⟨7513, 7769, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_82 :
    pcp101_odBoxOk 4
      ⟨7769, 8025, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_83 :
    pcp101_odBoxOk 4
      ⟨8025, 8281, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_84 :
    pcp101_odBoxOk 4
      ⟨8281, 8537, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_85 :
    pcp101_odBoxOk 4
      ⟨8537, 9049, 256, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_86 :
    pcp101_odBoxOk 4
      ⟨9049, 9561, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_87 :
    pcp101_odBoxOk 4
      ⟨9561, 10073, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_88 :
    pcp101_odBoxOk 4
      ⟨10073, 10585, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_89 :
    pcp101_odBoxOk 4
      ⟨10585, 11097, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_90 :
    pcp101_odBoxOk 4
      ⟨11097, 11609, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od4_s1_91 :
    pcp101_odBoxOk 4
      ⟨11609, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp101_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨1595, 1597, 256, 42, 12, 1, false⟩, ⟨1597, 1601, 256, 42, 12, 1, false⟩,
   ⟨1601, 1609, 256, 42, 12, 1, false⟩, ⟨1609, 1617, 256, 42, 11, 1, false⟩,
   ⟨1617, 1625, 256, 42, 10, 1, false⟩, ⟨1625, 1641, 256, 42, 13, 1, false⟩,
   ⟨1641, 1657, 256, 42, 10, 1, false⟩, ⟨1657, 1673, 256, 42, 9, 1, false⟩,
   ⟨1673, 1689, 256, 42, 9, 1, false⟩, ⟨1689, 1705, 256, 42, 9, 1, false⟩,
   ⟨1705, 1721, 256, 42, 8, 1, false⟩, ⟨1721, 1737, 256, 42, 8, 1, false⟩,
   ⟨1737, 1753, 256, 42, 7, 1, false⟩, ⟨1753, 1785, 256, 42, 10, 1, false⟩,
   ⟨1785, 1817, 256, 42, 9, 1, false⟩, ⟨1817, 1849, 256, 41, 8, 1, false⟩,
   ⟨1849, 1881, 256, 41, 8, 1, false⟩, ⟨1881, 1913, 256, 41, 7, 1, false⟩,
   ⟨1913, 1945, 256, 41, 7, 1, false⟩, ⟨1945, 1977, 256, 41, 7, 1, false⟩,
   ⟨1977, 2009, 256, 41, 7, 1, false⟩, ⟨2009, 2041, 256, 41, 7, 1, false⟩,
   ⟨2041, 2073, 256, 41, 7, 1, false⟩, ⟨2073, 2105, 256, 40, 7, 1, false⟩,
   ⟨2105, 2137, 256, 40, 7, 1, false⟩, ⟨2137, 2169, 256, 40, 7, 1, false⟩,
   ⟨2169, 2201, 256, 40, 7, 1, false⟩, ⟨2201, 2233, 256, 40, 7, 1, false⟩,
   ⟨2233, 2265, 256, 40, 7, 1, false⟩, ⟨2265, 2297, 256, 40, 7, 1, false⟩,
   ⟨2297, 2329, 256, 40, 6, 1, false⟩, ⟨2329, 2361, 256, 39, 6, 1, false⟩,
   ⟨2361, 2393, 256, 39, 6, 1, false⟩, ⟨2393, 2425, 256, 39, 6, 1, false⟩,
   ⟨2425, 2457, 256, 39, 6, 1, false⟩, ⟨2457, 2489, 256, 39, 6, 1, false⟩,
   ⟨2489, 2521, 256, 39, 6, 1, false⟩, ⟨2521, 2553, 256, 39, 6, 1, false⟩,
   ⟨2553, 2585, 256, 39, 6, 1, false⟩, ⟨2585, 2617, 256, 38, 6, 1, false⟩,
   ⟨2617, 2649, 256, 38, 6, 1, false⟩, ⟨2649, 2681, 256, 38, 6, 1, false⟩,
   ⟨2681, 2713, 256, 38, 6, 1, false⟩, ⟨2713, 2777, 256, 38, 9, 1, false⟩,
   ⟨2777, 2841, 256, 38, 8, 1, false⟩, ⟨2841, 2905, 256, 37, 7, 1, false⟩,
   ⟨2905, 2969, 256, 37, 7, 1, false⟩, ⟨2969, 3033, 256, 37, 7, 1, false⟩,
   ⟨3033, 3097, 256, 37, 7, 1, false⟩, ⟨3097, 3161, 256, 36, 6, 1, false⟩,
   ⟨3161, 3225, 256, 36, 6, 1, false⟩, ⟨3225, 3289, 256, 36, 6, 1, false⟩,
   ⟨3289, 3353, 256, 36, 5, 1, false⟩, ⟨3353, 3417, 256, 35, 5, 1, false⟩,
   ⟨3417, 3481, 256, 35, 5, 1, false⟩, ⟨3481, 3545, 256, 35, 5, 1, false⟩,
   ⟨3545, 3609, 256, 35, 5, 1, false⟩, ⟨3609, 3673, 256, 34, 5, 1, false⟩,
   ⟨3673, 3737, 256, 34, 5, 1, false⟩, ⟨3737, 3801, 256, 34, 5, 1, false⟩]
def pcp101_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨3801, 3929, 256, 34, 9, 1, false⟩, ⟨3929, 4057, 256, 33, 6, 1, false⟩,
   ⟨4057, 4185, 256, 33, 6, 1, false⟩, ⟨4185, 4313, 256, 32, 5, 1, false⟩,
   ⟨4313, 4441, 256, 32, 5, 1, false⟩, ⟨4441, 4569, 256, 31, 5, 1, false⟩,
   ⟨4569, 4697, 256, 31, 5, 1, false⟩, ⟨4697, 4825, 256, 30, 5, 1, false⟩,
   ⟨4825, 4953, 256, 30, 5, 1, false⟩, ⟨4953, 5081, 256, 29, 5, 1, false⟩,
   ⟨5081, 5209, 256, 29, 4, 1, false⟩, ⟨5209, 5337, 256, 28, 4, 1, false⟩,
   ⟨5337, 5465, 256, 28, 7, 0, false⟩, ⟨5465, 5721, 256, 27, 7, 1, false⟩,
   ⟨5721, 5977, 256, 26, 6, 1, false⟩, ⟨5977, 6233, 256, 25, 5, 1, false⟩,
   ⟨6233, 6489, 256, 24, 6, 0, false⟩, ⟨6489, 6745, 256, 23, 5, 0, false⟩,
   ⟨6745, 7001, 256, 22, 5, 0, false⟩, ⟨7001, 7257, 256, 21, 5, 0, false⟩,
   ⟨7257, 7513, 256, 20, 5, 0, false⟩, ⟨7513, 7769, 256, 19, 4, 0, false⟩,
   ⟨7769, 8025, 256, 18, 4, 0, false⟩, ⟨8025, 8281, 256, 17, 4, 0, false⟩,
   ⟨8281, 8537, 256, 16, 4, 0, false⟩, ⟨8537, 9049, 256, 15, 7, 1, false⟩,
   ⟨9049, 9561, 256, 13, 6, 0, false⟩, ⟨9561, 10073, 256, 11, 5, 0, false⟩,
   ⟨10073, 10585, 256, 9, 5, 0, false⟩, ⟨10585, 11097, 256, 7, 5, 0, false⟩,
   ⟨11097, 11609, 256, 5, 4, 0, false⟩, ⟨11609, 12288, 256, 3, 3, 0, false⟩]
def pcp101_od4_s1_boxes : List OddFastBox :=
  pcp101_od4_s1_boxes_c0 ++ pcp101_od4_s1_boxes_c1
private theorem pcp101_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 4 48 1 12288 256
      3801 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 4 48 1 12288 256
      1595 256 (pcp101_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_59 <|
  hr
private theorem pcp101_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 4 48 1 12288 256
      3801 256 pcp101_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od4_s1_91 <|
  checkOddSegFast_nil (by decide)
theorem pcp101_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 4 48 1 12288 256
      1595 256 pcp101_od4_s1_boxes = true :=
  pcp101_od4_s1_ok_s0 <|
  pcp101_od4_s1_ok_last

theorem pcp101_od4_s1 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 4
        1595 256 12288 256) :=
  pcp101_oddSeg 4 1595 256 (by decide) 12288 256 (by decide)
    pcp101_od4_s1_boxes rfl pcp101_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
