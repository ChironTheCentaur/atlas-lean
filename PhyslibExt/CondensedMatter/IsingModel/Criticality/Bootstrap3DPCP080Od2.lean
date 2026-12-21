/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP080Core

/-!
# Parent Odd Continuum Chunk 2 for `[509/1000,1021/2000]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp080_od2_s0_0 :
    pcp080_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp080_od2_s0_1 :
    pcp080_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od2_s0_2 :
    pcp080_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od2_s0_3 :
    pcp080_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od2_s0_4 :
    pcp080_odBoxOk 2
      ⟨105, 106, 32, 45, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp080_od2_s0_5 :
    pcp080_odBoxOk 2
      ⟨848, 849, 256, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp080_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 12, 1, true⟩,
   ⟨104, 105, 32, 45, 12, 1, true⟩, ⟨105, 106, 32, 45, 16, 5, true⟩,
   ⟨848, 849, 256, 51, 16, 4, true⟩]
theorem pcp080_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 2 48 1 849 256 24 8 pcp080_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp080_od2_s0 :
    OnRect 1018 1021 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp080_alpha 48 1 2
        24 8 849 256) :=
  pcp080_oddSeg 2 24 8 (by decide) 849 256 (by decide)
    pcp080_od2_s0_boxes rfl pcp080_od2_s0_ok

theorem pcp080_od2_s1_0 :
    pcp080_odBoxOk 2
      ⟨1249, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_1 :
    pcp080_odBoxOk 2
      ⟨1251, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_2 :
    pcp080_odBoxOk 2
      ⟨1255, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_3 :
    pcp080_odBoxOk 2
      ⟨1263, 1271, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_4 :
    pcp080_odBoxOk 2
      ⟨1271, 1279, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_5 :
    pcp080_odBoxOk 2
      ⟨1279, 1295, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_6 :
    pcp080_odBoxOk 2
      ⟨1295, 1311, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_7 :
    pcp080_odBoxOk 2
      ⟨1311, 1327, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_8 :
    pcp080_odBoxOk 2
      ⟨1327, 1343, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_9 :
    pcp080_odBoxOk 2
      ⟨1343, 1359, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_10 :
    pcp080_odBoxOk 2
      ⟨1359, 1375, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_11 :
    pcp080_odBoxOk 2
      ⟨1375, 1391, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_12 :
    pcp080_odBoxOk 2
      ⟨1391, 1407, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_13 :
    pcp080_odBoxOk 2
      ⟨1407, 1423, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_14 :
    pcp080_odBoxOk 2
      ⟨1423, 1455, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_15 :
    pcp080_odBoxOk 2
      ⟨1455, 1487, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_16 :
    pcp080_odBoxOk 2
      ⟨1487, 1519, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_17 :
    pcp080_odBoxOk 2
      ⟨1519, 1551, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_18 :
    pcp080_odBoxOk 2
      ⟨1551, 1583, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_19 :
    pcp080_odBoxOk 2
      ⟨1583, 1615, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_20 :
    pcp080_odBoxOk 2
      ⟨1615, 1647, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_21 :
    pcp080_odBoxOk 2
      ⟨1647, 1679, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_22 :
    pcp080_odBoxOk 2
      ⟨1679, 1711, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_23 :
    pcp080_odBoxOk 2
      ⟨1711, 1743, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_24 :
    pcp080_odBoxOk 2
      ⟨1743, 1775, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_25 :
    pcp080_odBoxOk 2
      ⟨1775, 1807, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_26 :
    pcp080_odBoxOk 2
      ⟨1807, 1839, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_27 :
    pcp080_odBoxOk 2
      ⟨1839, 1871, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_28 :
    pcp080_odBoxOk 2
      ⟨1871, 1903, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_29 :
    pcp080_odBoxOk 2
      ⟨1903, 1935, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_30 :
    pcp080_odBoxOk 2
      ⟨1935, 1967, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_31 :
    pcp080_odBoxOk 2
      ⟨1967, 1999, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_32 :
    pcp080_odBoxOk 2
      ⟨1999, 2031, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_33 :
    pcp080_odBoxOk 2
      ⟨2031, 2063, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_34 :
    pcp080_odBoxOk 2
      ⟨2063, 2095, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_35 :
    pcp080_odBoxOk 2
      ⟨2095, 2127, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_36 :
    pcp080_odBoxOk 2
      ⟨2127, 2159, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_37 :
    pcp080_odBoxOk 2
      ⟨2159, 2191, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_38 :
    pcp080_odBoxOk 2
      ⟨2191, 2223, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_39 :
    pcp080_odBoxOk 2
      ⟨2223, 2255, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_40 :
    pcp080_odBoxOk 2
      ⟨2255, 2319, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_41 :
    pcp080_odBoxOk 2
      ⟨2319, 2383, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_42 :
    pcp080_odBoxOk 2
      ⟨2383, 2447, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_43 :
    pcp080_odBoxOk 2
      ⟨2447, 2511, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_44 :
    pcp080_odBoxOk 2
      ⟨2511, 2575, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_45 :
    pcp080_odBoxOk 2
      ⟨2575, 2639, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_46 :
    pcp080_odBoxOk 2
      ⟨2639, 2703, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_47 :
    pcp080_odBoxOk 2
      ⟨2703, 2767, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_48 :
    pcp080_odBoxOk 2
      ⟨2767, 2831, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_49 :
    pcp080_odBoxOk 2
      ⟨2831, 2895, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_50 :
    pcp080_odBoxOk 2
      ⟨2895, 2959, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_51 :
    pcp080_odBoxOk 2
      ⟨2959, 3023, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_52 :
    pcp080_odBoxOk 2
      ⟨3023, 3087, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_53 :
    pcp080_odBoxOk 2
      ⟨3087, 3151, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_54 :
    pcp080_odBoxOk 2
      ⟨3151, 3215, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_55 :
    pcp080_odBoxOk 2
      ⟨3215, 3279, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_56 :
    pcp080_odBoxOk 2
      ⟨3279, 3407, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_57 :
    pcp080_odBoxOk 2
      ⟨3407, 3535, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_58 :
    pcp080_odBoxOk 2
      ⟨3535, 3663, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_59 :
    pcp080_odBoxOk 2
      ⟨3663, 3791, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_60 :
    pcp080_odBoxOk 2
      ⟨3791, 3919, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_61 :
    pcp080_odBoxOk 2
      ⟨3919, 4047, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_62 :
    pcp080_odBoxOk 2
      ⟨4047, 4175, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_63 :
    pcp080_odBoxOk 2
      ⟨4175, 4303, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_64 :
    pcp080_odBoxOk 2
      ⟨4303, 4431, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_65 :
    pcp080_odBoxOk 2
      ⟨4431, 4559, 256, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_66 :
    pcp080_odBoxOk 2
      ⟨4559, 4815, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_67 :
    pcp080_odBoxOk 2
      ⟨4815, 5071, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_68 :
    pcp080_odBoxOk 2
      ⟨5071, 5327, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_69 :
    pcp080_odBoxOk 2
      ⟨5327, 5583, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_70 :
    pcp080_odBoxOk 2
      ⟨5583, 5839, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_71 :
    pcp080_odBoxOk 2
      ⟨5839, 6095, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_72 :
    pcp080_odBoxOk 2
      ⟨6095, 6351, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_73 :
    pcp080_odBoxOk 2
      ⟨6351, 6607, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_74 :
    pcp080_odBoxOk 2
      ⟨6607, 6863, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_75 :
    pcp080_odBoxOk 2
      ⟨6863, 7375, 256, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_76 :
    pcp080_odBoxOk 2
      ⟨7375, 7887, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_77 :
    pcp080_odBoxOk 2
      ⟨7887, 8399, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_78 :
    pcp080_odBoxOk 2
      ⟨8399, 8911, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_79 :
    pcp080_odBoxOk 2
      ⟨8911, 9423, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_80 :
    pcp080_odBoxOk 2
      ⟨9423, 9935, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_81 :
    pcp080_odBoxOk 2
      ⟨9935, 10447, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_82 :
    pcp080_odBoxOk 2
      ⟨10447, 10959, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_83 :
    pcp080_odBoxOk 2
      ⟨10959, 11471, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od2_s1_84 :
    pcp080_odBoxOk 2
      ⟨11471, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp080_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1249, 1251, 256, 44, 12, 1, false⟩, ⟨1251, 1255, 256, 44, 12, 1, false⟩,
   ⟨1255, 1263, 256, 44, 12, 1, false⟩, ⟨1263, 1271, 256, 44, 11, 1, false⟩,
   ⟨1271, 1279, 256, 44, 11, 1, false⟩, ⟨1279, 1295, 256, 44, 14, 1, false⟩,
   ⟨1295, 1311, 256, 43, 11, 1, false⟩, ⟨1311, 1327, 256, 43, 10, 1, false⟩,
   ⟨1327, 1343, 256, 43, 10, 1, false⟩, ⟨1343, 1359, 256, 43, 10, 1, false⟩,
   ⟨1359, 1375, 256, 43, 9, 1, false⟩, ⟨1375, 1391, 256, 43, 9, 1, false⟩,
   ⟨1391, 1407, 256, 43, 9, 1, false⟩, ⟨1407, 1423, 256, 43, 9, 1, false⟩,
   ⟨1423, 1455, 256, 43, 12, 1, false⟩, ⟨1455, 1487, 256, 43, 10, 1, false⟩,
   ⟨1487, 1519, 256, 43, 9, 1, false⟩, ⟨1519, 1551, 256, 43, 9, 1, false⟩,
   ⟨1551, 1583, 256, 42, 9, 1, false⟩, ⟨1583, 1615, 256, 42, 8, 1, false⟩,
   ⟨1615, 1647, 256, 42, 8, 1, false⟩, ⟨1647, 1679, 256, 42, 8, 1, false⟩,
   ⟨1679, 1711, 256, 42, 8, 1, false⟩, ⟨1711, 1743, 256, 42, 8, 1, false⟩,
   ⟨1743, 1775, 256, 42, 7, 1, false⟩, ⟨1775, 1807, 256, 42, 7, 1, false⟩,
   ⟨1807, 1839, 256, 41, 7, 1, false⟩, ⟨1839, 1871, 256, 41, 7, 1, false⟩,
   ⟨1871, 1903, 256, 41, 7, 1, false⟩, ⟨1903, 1935, 256, 41, 7, 1, false⟩,
   ⟨1935, 1967, 256, 41, 7, 1, false⟩, ⟨1967, 1999, 256, 41, 7, 1, false⟩,
   ⟨1999, 2031, 256, 41, 7, 1, false⟩, ⟨2031, 2063, 256, 41, 7, 1, false⟩,
   ⟨2063, 2095, 256, 40, 7, 1, false⟩, ⟨2095, 2127, 256, 40, 7, 1, false⟩,
   ⟨2127, 2159, 256, 40, 7, 1, false⟩, ⟨2159, 2191, 256, 40, 7, 1, false⟩,
   ⟨2191, 2223, 256, 40, 7, 1, false⟩, ⟨2223, 2255, 256, 40, 7, 1, false⟩,
   ⟨2255, 2319, 256, 40, 10, 1, false⟩, ⟨2319, 2383, 256, 39, 9, 1, false⟩,
   ⟨2383, 2447, 256, 39, 8, 1, false⟩, ⟨2447, 2511, 256, 39, 8, 1, false⟩,
   ⟨2511, 2575, 256, 39, 7, 1, false⟩, ⟨2575, 2639, 256, 38, 7, 1, false⟩,
   ⟨2639, 2703, 256, 38, 7, 1, false⟩, ⟨2703, 2767, 256, 38, 7, 1, false⟩,
   ⟨2767, 2831, 256, 38, 7, 1, false⟩, ⟨2831, 2895, 256, 37, 6, 1, false⟩,
   ⟨2895, 2959, 256, 37, 6, 1, false⟩, ⟨2959, 3023, 256, 37, 6, 1, false⟩,
   ⟨3023, 3087, 256, 37, 5, 1, false⟩, ⟨3087, 3151, 256, 36, 5, 1, false⟩,
   ⟨3151, 3215, 256, 36, 5, 1, false⟩, ⟨3215, 3279, 256, 36, 5, 1, false⟩,
   ⟨3279, 3407, 256, 36, 8, 1, false⟩, ⟨3407, 3535, 256, 35, 7, 1, false⟩,
   ⟨3535, 3663, 256, 35, 6, 1, false⟩, ⟨3663, 3791, 256, 34, 6, 1, false⟩]
def pcp080_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨3791, 3919, 256, 34, 5, 1, false⟩, ⟨3919, 4047, 256, 33, 5, 1, false⟩,
   ⟨4047, 4175, 256, 33, 5, 1, false⟩, ⟨4175, 4303, 256, 32, 5, 1, false⟩,
   ⟨4303, 4431, 256, 32, 5, 1, false⟩, ⟨4431, 4559, 256, 31, 4, 1, false⟩,
   ⟨4559, 4815, 256, 31, 7, 1, false⟩, ⟨4815, 5071, 256, 30, 6, 1, false⟩,
   ⟨5071, 5327, 256, 29, 5, 1, false⟩, ⟨5327, 5583, 256, 28, 6, 0, false⟩,
   ⟨5583, 5839, 256, 27, 5, 0, false⟩, ⟨5839, 6095, 256, 26, 5, 0, false⟩,
   ⟨6095, 6351, 256, 25, 5, 0, false⟩, ⟨6351, 6607, 256, 24, 4, 0, false⟩,
   ⟨6607, 6863, 256, 23, 4, 0, false⟩, ⟨6863, 7375, 256, 22, 6, 1, false⟩,
   ⟨7375, 7887, 256, 20, 6, 0, false⟩, ⟨7887, 8399, 256, 18, 5, 0, false⟩,
   ⟨8399, 8911, 256, 16, 5, 0, false⟩, ⟨8911, 9423, 256, 14, 5, 0, false⟩,
   ⟨9423, 9935, 256, 12, 4, 0, false⟩, ⟨9935, 10447, 256, 10, 4, 0, false⟩,
   ⟨10447, 10959, 256, 8, 4, 0, false⟩, ⟨10959, 11471, 256, 6, 4, 0, false⟩,
   ⟨11471, 12288, 256, 4, 4, 0, false⟩]
def pcp080_od2_s1_boxes : List OddFastBox :=
  pcp080_od2_s1_boxes_c0 ++ pcp080_od2_s1_boxes_c1
private theorem pcp080_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 2 48 1 12288 256
      3791 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 2 48 1 12288 256
      1249 256 (pcp080_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_59 <|
  hr
private theorem pcp080_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 2 48 1 12288 256
      3791 256 pcp080_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od2_s1_84 <|
  checkOddSegFast_nil (by decide)
theorem pcp080_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 2 48 1 12288 256
      1249 256 pcp080_od2_s1_boxes = true :=
  pcp080_od2_s1_ok_s0 <|
  pcp080_od2_s1_ok_last

theorem pcp080_od2_s1 :
    OnRect 1018 1021 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp080_alpha 48 1 2
        1249 256 12288 256) :=
  pcp080_oddSeg 2 1249 256 (by decide) 12288 256 (by decide)
    pcp080_od2_s1_boxes rfl pcp080_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
