/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od4_s0_0 :
    pcp102_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_1 :
    pcp102_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_2 :
    pcp102_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_3 :
    pcp102_odBoxOk 4
      ⟨43, 44, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_4 :
    pcp102_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_5 :
    pcp102_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_6 :
    pcp102_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_7 :
    pcp102_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_8 :
    pcp102_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_9 :
    pcp102_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_10 :
    pcp102_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_11 :
    pcp102_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_12 :
    pcp102_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_13 :
    pcp102_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_14 :
    pcp102_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_15 :
    pcp102_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_16 :
    pcp102_odBoxOk 4
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_17 :
    pcp102_odBoxOk 4
      ⟨770, 771, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_18 :
    pcp102_odBoxOk 4
      ⟨771, 772, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s0_19 :
    pcp102_odBoxOk 4
      ⟨1544, 1545, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
def pcp102_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨42, 43, 8, 43, 11, 1, true⟩,
   ⟨43, 44, 8, 43, 12, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 11, 1, false⟩,
   ⟨383, 384, 64, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 13, 1, false⟩,
   ⟨770, 771, 128, 42, 13, 1, false⟩, ⟨771, 772, 128, 42, 14, 1, false⟩,
   ⟨1544, 1545, 256, 48, 16, 1, false⟩]
theorem pcp102_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 4 48 1 1545 256 40 8 pcp102_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od4_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 4
        40 8 1545 256) :=
  pcp102_oddSeg 4 40 8 (by decide) 1545 256 (by decide)
    pcp102_od4_s0_boxes rfl pcp102_od4_s0_ok

theorem pcp102_od4_s1_0 :
    pcp102_odBoxOk 4
      ⟨1577, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_1 :
    pcp102_odBoxOk 4
      ⟨1579, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_2 :
    pcp102_odBoxOk 4
      ⟨1583, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_3 :
    pcp102_odBoxOk 4
      ⟨1587, 1595, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_4 :
    pcp102_odBoxOk 4
      ⟨1595, 1603, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_5 :
    pcp102_odBoxOk 4
      ⟨1603, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_6 :
    pcp102_odBoxOk 4
      ⟨1611, 1619, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_7 :
    pcp102_odBoxOk 4
      ⟨1619, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_8 :
    pcp102_odBoxOk 4
      ⟨1627, 1643, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_9 :
    pcp102_odBoxOk 4
      ⟨1643, 1659, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_10 :
    pcp102_odBoxOk 4
      ⟨1659, 1675, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_11 :
    pcp102_odBoxOk 4
      ⟨1675, 1691, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_12 :
    pcp102_odBoxOk 4
      ⟨1691, 1707, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_13 :
    pcp102_odBoxOk 4
      ⟨1707, 1723, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_14 :
    pcp102_odBoxOk 4
      ⟨1723, 1739, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_15 :
    pcp102_odBoxOk 4
      ⟨1739, 1755, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_16 :
    pcp102_odBoxOk 4
      ⟨1755, 1787, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_17 :
    pcp102_odBoxOk 4
      ⟨1787, 1819, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_18 :
    pcp102_odBoxOk 4
      ⟨1819, 1851, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_19 :
    pcp102_odBoxOk 4
      ⟨1851, 1883, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_20 :
    pcp102_odBoxOk 4
      ⟨1883, 1915, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_21 :
    pcp102_odBoxOk 4
      ⟨1915, 1947, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_22 :
    pcp102_odBoxOk 4
      ⟨1947, 1979, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_23 :
    pcp102_odBoxOk 4
      ⟨1979, 2011, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_24 :
    pcp102_odBoxOk 4
      ⟨2011, 2043, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_25 :
    pcp102_odBoxOk 4
      ⟨2043, 2075, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_26 :
    pcp102_odBoxOk 4
      ⟨2075, 2107, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_27 :
    pcp102_odBoxOk 4
      ⟨2107, 2139, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_28 :
    pcp102_odBoxOk 4
      ⟨2139, 2171, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_29 :
    pcp102_odBoxOk 4
      ⟨2171, 2203, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_30 :
    pcp102_odBoxOk 4
      ⟨2203, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_31 :
    pcp102_odBoxOk 4
      ⟨2235, 2267, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_32 :
    pcp102_odBoxOk 4
      ⟨2267, 2299, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_33 :
    pcp102_odBoxOk 4
      ⟨2299, 2331, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_34 :
    pcp102_odBoxOk 4
      ⟨2331, 2363, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_35 :
    pcp102_odBoxOk 4
      ⟨2363, 2395, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_36 :
    pcp102_odBoxOk 4
      ⟨2395, 2427, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_37 :
    pcp102_odBoxOk 4
      ⟨2427, 2459, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_38 :
    pcp102_odBoxOk 4
      ⟨2459, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_39 :
    pcp102_odBoxOk 4
      ⟨2491, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_40 :
    pcp102_odBoxOk 4
      ⟨2523, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_41 :
    pcp102_odBoxOk 4
      ⟨2555, 2587, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_42 :
    pcp102_odBoxOk 4
      ⟨2587, 2619, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_43 :
    pcp102_odBoxOk 4
      ⟨2619, 2651, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_44 :
    pcp102_odBoxOk 4
      ⟨2651, 2683, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_45 :
    pcp102_odBoxOk 4
      ⟨2683, 2715, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_46 :
    pcp102_odBoxOk 4
      ⟨2715, 2747, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_47 :
    pcp102_odBoxOk 4
      ⟨2747, 2779, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_48 :
    pcp102_odBoxOk 4
      ⟨2779, 2811, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_49 :
    pcp102_odBoxOk 4
      ⟨2811, 2843, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_50 :
    pcp102_odBoxOk 4
      ⟨2843, 2875, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_51 :
    pcp102_odBoxOk 4
      ⟨2875, 2907, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_52 :
    pcp102_odBoxOk 4
      ⟨2907, 2939, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_53 :
    pcp102_odBoxOk 4
      ⟨2939, 2971, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_54 :
    pcp102_odBoxOk 4
      ⟨2971, 3035, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_55 :
    pcp102_odBoxOk 4
      ⟨3035, 3099, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_56 :
    pcp102_odBoxOk 4
      ⟨3099, 3163, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_57 :
    pcp102_odBoxOk 4
      ⟨3163, 3227, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_58 :
    pcp102_odBoxOk 4
      ⟨3227, 3291, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_59 :
    pcp102_odBoxOk 4
      ⟨3291, 3355, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_60 :
    pcp102_odBoxOk 4
      ⟨3355, 3419, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_61 :
    pcp102_odBoxOk 4
      ⟨3419, 3483, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_62 :
    pcp102_odBoxOk 4
      ⟨3483, 3547, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_63 :
    pcp102_odBoxOk 4
      ⟨3547, 3611, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_64 :
    pcp102_odBoxOk 4
      ⟨3611, 3675, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_65 :
    pcp102_odBoxOk 4
      ⟨3675, 3803, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_66 :
    pcp102_odBoxOk 4
      ⟨3803, 3931, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_67 :
    pcp102_odBoxOk 4
      ⟨3931, 4059, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_68 :
    pcp102_odBoxOk 4
      ⟨4059, 4187, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_69 :
    pcp102_odBoxOk 4
      ⟨4187, 4315, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_70 :
    pcp102_odBoxOk 4
      ⟨4315, 4443, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_71 :
    pcp102_odBoxOk 4
      ⟨4443, 4571, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_72 :
    pcp102_odBoxOk 4
      ⟨4571, 4699, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_73 :
    pcp102_odBoxOk 4
      ⟨4699, 4827, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_74 :
    pcp102_odBoxOk 4
      ⟨4827, 4955, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_75 :
    pcp102_odBoxOk 4
      ⟨4955, 5211, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_76 :
    pcp102_odBoxOk 4
      ⟨5211, 5467, 256, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_77 :
    pcp102_odBoxOk 4
      ⟨5467, 5723, 256, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_78 :
    pcp102_odBoxOk 4
      ⟨5723, 5979, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_79 :
    pcp102_odBoxOk 4
      ⟨5979, 6235, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_80 :
    pcp102_odBoxOk 4
      ⟨6235, 6491, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_81 :
    pcp102_odBoxOk 4
      ⟨6491, 6747, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_82 :
    pcp102_odBoxOk 4
      ⟨6747, 7003, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_83 :
    pcp102_odBoxOk 4
      ⟨7003, 7259, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_84 :
    pcp102_odBoxOk 4
      ⟨7259, 7515, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_85 :
    pcp102_odBoxOk 4
      ⟨7515, 8027, 256, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_86 :
    pcp102_odBoxOk 4
      ⟨8027, 8539, 256, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_87 :
    pcp102_odBoxOk 4
      ⟨8539, 9051, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_88 :
    pcp102_odBoxOk 4
      ⟨9051, 9563, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_89 :
    pcp102_odBoxOk 4
      ⟨9563, 10075, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_90 :
    pcp102_odBoxOk 4
      ⟨10075, 10587, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_91 :
    pcp102_odBoxOk 4
      ⟨10587, 11099, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_92 :
    pcp102_odBoxOk 4
      ⟨11099, 11611, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od4_s1_93 :
    pcp102_odBoxOk 4
      ⟨11611, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨1577, 1579, 256, 42, 13, 1, false⟩, ⟨1579, 1583, 256, 42, 13, 1, false⟩,
   ⟨1583, 1587, 256, 42, 11, 1, false⟩, ⟨1587, 1595, 256, 42, 13, 1, false⟩,
   ⟨1595, 1603, 256, 42, 11, 1, false⟩, ⟨1603, 1611, 256, 42, 11, 1, false⟩,
   ⟨1611, 1619, 256, 42, 10, 1, false⟩, ⟨1619, 1627, 256, 42, 10, 1, false⟩,
   ⟨1627, 1643, 256, 42, 11, 1, false⟩, ⟨1643, 1659, 256, 42, 10, 1, false⟩,
   ⟨1659, 1675, 256, 42, 9, 1, false⟩, ⟨1675, 1691, 256, 42, 9, 1, false⟩,
   ⟨1691, 1707, 256, 42, 9, 1, false⟩, ⟨1707, 1723, 256, 42, 9, 1, false⟩,
   ⟨1723, 1739, 256, 42, 8, 1, false⟩, ⟨1739, 1755, 256, 42, 8, 1, false⟩,
   ⟨1755, 1787, 256, 42, 11, 1, false⟩, ⟨1787, 1819, 256, 42, 9, 1, false⟩,
   ⟨1819, 1851, 256, 41, 9, 1, false⟩, ⟨1851, 1883, 256, 41, 8, 1, false⟩,
   ⟨1883, 1915, 256, 41, 8, 1, false⟩, ⟨1915, 1947, 256, 41, 8, 1, false⟩,
   ⟨1947, 1979, 256, 41, 7, 1, false⟩, ⟨1979, 2011, 256, 41, 7, 1, false⟩,
   ⟨2011, 2043, 256, 41, 7, 1, false⟩, ⟨2043, 2075, 256, 41, 7, 1, false⟩,
   ⟨2075, 2107, 256, 40, 7, 1, false⟩, ⟨2107, 2139, 256, 40, 7, 1, false⟩,
   ⟨2139, 2171, 256, 40, 7, 1, false⟩, ⟨2171, 2203, 256, 40, 7, 1, false⟩,
   ⟨2203, 2235, 256, 40, 7, 1, false⟩, ⟨2235, 2267, 256, 40, 7, 1, false⟩,
   ⟨2267, 2299, 256, 40, 7, 1, false⟩, ⟨2299, 2331, 256, 40, 7, 1, false⟩,
   ⟨2331, 2363, 256, 39, 7, 1, false⟩, ⟨2363, 2395, 256, 39, 7, 1, false⟩,
   ⟨2395, 2427, 256, 39, 7, 1, false⟩, ⟨2427, 2459, 256, 39, 7, 1, false⟩,
   ⟨2459, 2491, 256, 39, 7, 1, false⟩, ⟨2491, 2523, 256, 39, 7, 1, false⟩,
   ⟨2523, 2555, 256, 39, 7, 1, false⟩, ⟨2555, 2587, 256, 39, 7, 1, false⟩,
   ⟨2587, 2619, 256, 38, 7, 1, false⟩, ⟨2619, 2651, 256, 38, 7, 1, false⟩,
   ⟨2651, 2683, 256, 38, 7, 1, false⟩, ⟨2683, 2715, 256, 38, 7, 1, false⟩,
   ⟨2715, 2747, 256, 38, 7, 1, false⟩, ⟨2747, 2779, 256, 38, 7, 1, false⟩,
   ⟨2779, 2811, 256, 38, 7, 1, false⟩, ⟨2811, 2843, 256, 38, 7, 1, false⟩,
   ⟨2843, 2875, 256, 37, 7, 1, false⟩, ⟨2875, 2907, 256, 37, 6, 1, false⟩,
   ⟨2907, 2939, 256, 37, 6, 1, false⟩, ⟨2939, 2971, 256, 37, 6, 1, false⟩,
   ⟨2971, 3035, 256, 37, 9, 1, false⟩, ⟨3035, 3099, 256, 37, 7, 1, false⟩,
   ⟨3099, 3163, 256, 36, 7, 1, false⟩, ⟨3163, 3227, 256, 36, 7, 1, false⟩,
   ⟨3227, 3291, 256, 36, 6, 1, false⟩, ⟨3291, 3355, 256, 36, 6, 1, false⟩]
def pcp102_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨3355, 3419, 256, 35, 5, 1, false⟩, ⟨3419, 3483, 256, 35, 5, 1, false⟩,
   ⟨3483, 3547, 256, 35, 5, 1, false⟩, ⟨3547, 3611, 256, 35, 5, 1, false⟩,
   ⟨3611, 3675, 256, 34, 5, 1, false⟩, ⟨3675, 3803, 256, 34, 7, 1, false⟩,
   ⟨3803, 3931, 256, 34, 6, 1, false⟩, ⟨3931, 4059, 256, 33, 6, 1, false⟩,
   ⟨4059, 4187, 256, 33, 5, 1, false⟩, ⟨4187, 4315, 256, 32, 5, 1, false⟩,
   ⟨4315, 4443, 256, 32, 5, 1, false⟩, ⟨4443, 4571, 256, 31, 5, 1, false⟩,
   ⟨4571, 4699, 256, 31, 5, 1, false⟩, ⟨4699, 4827, 256, 30, 5, 1, false⟩,
   ⟨4827, 4955, 256, 30, 5, 1, false⟩, ⟨4955, 5211, 256, 29, 7, 1, false⟩,
   ⟨5211, 5467, 256, 28, 6, 1, false⟩, ⟨5467, 5723, 256, 27, 5, 1, false⟩,
   ⟨5723, 5979, 256, 26, 6, 0, false⟩, ⟨5979, 6235, 256, 25, 5, 0, false⟩,
   ⟨6235, 6491, 256, 24, 5, 0, false⟩, ⟨6491, 6747, 256, 23, 5, 0, false⟩,
   ⟨6747, 7003, 256, 22, 4, 0, false⟩, ⟨7003, 7259, 256, 21, 4, 0, false⟩,
   ⟨7259, 7515, 256, 20, 4, 0, false⟩, ⟨7515, 8027, 256, 19, 6, 1, false⟩,
   ⟨8027, 8539, 256, 17, 6, 0, false⟩, ⟨8539, 9051, 256, 15, 5, 0, false⟩,
   ⟨9051, 9563, 256, 13, 5, 0, false⟩, ⟨9563, 10075, 256, 11, 5, 0, false⟩,
   ⟨10075, 10587, 256, 9, 4, 0, false⟩, ⟨10587, 11099, 256, 7, 4, 0, false⟩,
   ⟨11099, 11611, 256, 5, 4, 0, false⟩, ⟨11611, 12288, 256, 3, 3, 0, false⟩]
def pcp102_od4_s1_boxes : List OddFastBox :=
  pcp102_od4_s1_boxes_c0 ++ pcp102_od4_s1_boxes_c1
private theorem pcp102_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 4 48 1 12288 256
      3355 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 4 48 1 12288 256
      1577 256 (pcp102_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_59 <|
  hr
private theorem pcp102_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 4 48 1 12288 256
      3355 256 pcp102_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od4_s1_93 <|
  checkOddSegFast_nil (by decide)
theorem pcp102_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 4 48 1 12288 256
      1577 256 pcp102_od4_s1_boxes = true :=
  pcp102_od4_s1_ok_s0 <|
  pcp102_od4_s1_ok_last

theorem pcp102_od4_s1 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 4
        1577 256 12288 256) :=
  pcp102_oddSeg 4 1577 256 (by decide) 12288 256 (by decide)
    pcp102_od4_s1_boxes rfl pcp102_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
