/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP121Core

/-!
# Parent Odd Continuum Chunk 4 for `[2057/4000,103/200]x[1089/800,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp121_od4_s0_0 :
    pcp121_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_1 :
    pcp121_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_2 :
    pcp121_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_3 :
    pcp121_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_4 :
    pcp121_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_5 :
    pcp121_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_6 :
    pcp121_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_7 :
    pcp121_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_8 :
    pcp121_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_9 :
    pcp121_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_10 :
    pcp121_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_11 :
    pcp121_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_12 :
    pcp121_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_13 :
    pcp121_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_14 :
    pcp121_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_15 :
    pcp121_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_16 :
    pcp121_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_17 :
    pcp121_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_18 :
    pcp121_odBoxOk 4
      ⟨387, 388, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_19 :
    pcp121_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_20 :
    pcp121_odBoxOk 4
      ⟨777, 778, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_21 :
    pcp121_odBoxOk 4
      ⟨1556, 1557, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_22 :
    pcp121_odBoxOk 4
      ⟨3114, 3115, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s0_23 :
    pcp121_odBoxOk 4
      ⟨6230, 6231, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp121_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 9, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨384, 385, 64, 42, 11, 1, false⟩, ⟨385, 386, 64, 42, 11, 1, false⟩,
   ⟨386, 387, 64, 42, 13, 1, false⟩, ⟨387, 388, 64, 42, 14, 1, false⟩,
   ⟨776, 777, 128, 42, 13, 1, false⟩, ⟨777, 778, 128, 42, 15, 1, false⟩,
   ⟨1556, 1557, 256, 48, 15, 1, false⟩, ⟨3114, 3115, 512, 48, 16, 1, false⟩,
   ⟨6230, 6231, 1024, 48, 17, 2, false⟩]
theorem pcp121_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 4 48 1 6231 1024 40 8 pcp121_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od4_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 4
        40 8 6231 1024) :=
  pcp121_oddSeg 4 40 8 (by decide) 6231 1024 (by decide)
    pcp121_od4_s0_boxes rfl pcp121_od4_s0_ok

theorem pcp121_od4_s1_0 :
    pcp121_odBoxOk 4
      ⟨6263, 6265, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_1 :
    pcp121_odBoxOk 4
      ⟨6265, 6269, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_2 :
    pcp121_odBoxOk 4
      ⟨6269, 6277, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_3 :
    pcp121_odBoxOk 4
      ⟨6277, 6293, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_4 :
    pcp121_odBoxOk 4
      ⟨6293, 6309, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_5 :
    pcp121_odBoxOk 4
      ⟨6309, 6325, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_6 :
    pcp121_odBoxOk 4
      ⟨6325, 6357, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_7 :
    pcp121_odBoxOk 4
      ⟨6357, 6389, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_8 :
    pcp121_odBoxOk 4
      ⟨6389, 6421, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_9 :
    pcp121_odBoxOk 4
      ⟨6421, 6453, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_10 :
    pcp121_odBoxOk 4
      ⟨6453, 6485, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_11 :
    pcp121_odBoxOk 4
      ⟨6485, 6549, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_12 :
    pcp121_odBoxOk 4
      ⟨6549, 6613, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_13 :
    pcp121_odBoxOk 4
      ⟨6613, 6677, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_14 :
    pcp121_odBoxOk 4
      ⟨6677, 6741, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_15 :
    pcp121_odBoxOk 4
      ⟨6741, 6805, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_16 :
    pcp121_odBoxOk 4
      ⟨6805, 6869, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_17 :
    pcp121_odBoxOk 4
      ⟨6869, 6933, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_18 :
    pcp121_odBoxOk 4
      ⟨6933, 6997, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_19 :
    pcp121_odBoxOk 4
      ⟨6997, 7125, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_20 :
    pcp121_odBoxOk 4
      ⟨7125, 7253, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_21 :
    pcp121_odBoxOk 4
      ⟨7253, 7381, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_22 :
    pcp121_odBoxOk 4
      ⟨7381, 7509, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_23 :
    pcp121_odBoxOk 4
      ⟨7509, 7637, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_24 :
    pcp121_odBoxOk 4
      ⟨7637, 7765, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_25 :
    pcp121_odBoxOk 4
      ⟨7765, 7893, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_26 :
    pcp121_odBoxOk 4
      ⟨7893, 8021, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_27 :
    pcp121_odBoxOk 4
      ⟨8021, 8149, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_28 :
    pcp121_odBoxOk 4
      ⟨8149, 8277, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_29 :
    pcp121_odBoxOk 4
      ⟨8277, 8405, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_30 :
    pcp121_odBoxOk 4
      ⟨8405, 8533, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_31 :
    pcp121_odBoxOk 4
      ⟨8533, 8661, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_32 :
    pcp121_odBoxOk 4
      ⟨8661, 8789, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_33 :
    pcp121_odBoxOk 4
      ⟨8789, 8917, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_34 :
    pcp121_odBoxOk 4
      ⟨8917, 9045, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_35 :
    pcp121_odBoxOk 4
      ⟨9045, 9173, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_36 :
    pcp121_odBoxOk 4
      ⟨9173, 9301, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_37 :
    pcp121_odBoxOk 4
      ⟨9301, 9429, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_38 :
    pcp121_odBoxOk 4
      ⟨9429, 9557, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_39 :
    pcp121_odBoxOk 4
      ⟨9557, 9685, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_40 :
    pcp121_odBoxOk 4
      ⟨9685, 9813, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_41 :
    pcp121_odBoxOk 4
      ⟨9813, 9941, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_42 :
    pcp121_odBoxOk 4
      ⟨9941, 10069, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_43 :
    pcp121_odBoxOk 4
      ⟨10069, 10197, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_44 :
    pcp121_odBoxOk 4
      ⟨10197, 10325, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_45 :
    pcp121_odBoxOk 4
      ⟨10325, 10453, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_46 :
    pcp121_odBoxOk 4
      ⟨10453, 10581, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_47 :
    pcp121_odBoxOk 4
      ⟨10581, 10709, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_48 :
    pcp121_odBoxOk 4
      ⟨10709, 10837, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_49 :
    pcp121_odBoxOk 4
      ⟨10837, 10965, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_50 :
    pcp121_odBoxOk 4
      ⟨10965, 11093, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_51 :
    pcp121_odBoxOk 4
      ⟨11093, 11221, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_52 :
    pcp121_odBoxOk 4
      ⟨11221, 11349, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_53 :
    pcp121_odBoxOk 4
      ⟨11349, 11477, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_54 :
    pcp121_odBoxOk 4
      ⟨11477, 11605, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_55 :
    pcp121_odBoxOk 4
      ⟨11605, 11733, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_56 :
    pcp121_odBoxOk 4
      ⟨11733, 11861, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_57 :
    pcp121_odBoxOk 4
      ⟨11861, 12117, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_58 :
    pcp121_odBoxOk 4
      ⟨12117, 12373, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_59 :
    pcp121_odBoxOk 4
      ⟨12373, 12629, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_60 :
    pcp121_odBoxOk 4
      ⟨12629, 12885, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_61 :
    pcp121_odBoxOk 4
      ⟨12885, 13141, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_62 :
    pcp121_odBoxOk 4
      ⟨13141, 13397, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_63 :
    pcp121_odBoxOk 4
      ⟨13397, 13653, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_64 :
    pcp121_odBoxOk 4
      ⟨13653, 13909, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_65 :
    pcp121_odBoxOk 4
      ⟨13909, 14165, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_66 :
    pcp121_odBoxOk 4
      ⟨14165, 14421, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_67 :
    pcp121_odBoxOk 4
      ⟨14421, 14677, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_68 :
    pcp121_odBoxOk 4
      ⟨14677, 14933, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_69 :
    pcp121_odBoxOk 4
      ⟨14933, 15445, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_70 :
    pcp121_odBoxOk 4
      ⟨15445, 15957, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_71 :
    pcp121_odBoxOk 4
      ⟨15957, 16469, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_72 :
    pcp121_odBoxOk 4
      ⟨16469, 16981, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_73 :
    pcp121_odBoxOk 4
      ⟨16981, 17493, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_74 :
    pcp121_odBoxOk 4
      ⟨17493, 18005, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_75 :
    pcp121_odBoxOk 4
      ⟨18005, 18517, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_76 :
    pcp121_odBoxOk 4
      ⟨18517, 19029, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_77 :
    pcp121_odBoxOk 4
      ⟨19029, 19541, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_78 :
    pcp121_odBoxOk 4
      ⟨19541, 20053, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_79 :
    pcp121_odBoxOk 4
      ⟨20053, 20565, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_80 :
    pcp121_odBoxOk 4
      ⟨20565, 21589, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_81 :
    pcp121_odBoxOk 4
      ⟨21589, 22613, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_82 :
    pcp121_odBoxOk 4
      ⟨22613, 23637, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_83 :
    pcp121_odBoxOk 4
      ⟨23637, 24661, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_84 :
    pcp121_odBoxOk 4
      ⟨24661, 25685, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_85 :
    pcp121_odBoxOk 4
      ⟨25685, 26709, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_86 :
    pcp121_odBoxOk 4
      ⟨26709, 27733, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_87 :
    pcp121_odBoxOk 4
      ⟨27733, 28757, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_88 :
    pcp121_odBoxOk 4
      ⟨28757, 29781, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_89 :
    pcp121_odBoxOk 4
      ⟨29781, 30805, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_90 :
    pcp121_odBoxOk 4
      ⟨30805, 31829, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_91 :
    pcp121_odBoxOk 4
      ⟨31829, 33877, 1024, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_92 :
    pcp121_odBoxOk 4
      ⟨33877, 35925, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_93 :
    pcp121_odBoxOk 4
      ⟨35925, 37973, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_94 :
    pcp121_odBoxOk 4
      ⟨37973, 40021, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_95 :
    pcp121_odBoxOk 4
      ⟨40021, 42069, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_96 :
    pcp121_odBoxOk 4
      ⟨42069, 44117, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_97 :
    pcp121_odBoxOk 4
      ⟨44117, 46165, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od4_s1_98 :
    pcp121_odBoxOk 4
      ⟨46165, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6263, 6265, 1024, 48, 13, 1, false⟩, ⟨6265, 6269, 1024, 48, 13, 1, false⟩,
   ⟨6269, 6277, 1024, 42, 13, 1, false⟩, ⟨6277, 6293, 1024, 42, 14, 1, false⟩,
   ⟨6293, 6309, 1024, 42, 13, 1, false⟩, ⟨6309, 6325, 1024, 42, 11, 1, false⟩,
   ⟨6325, 6357, 1024, 42, 13, 1, false⟩, ⟨6357, 6389, 1024, 42, 11, 1, false⟩,
   ⟨6389, 6421, 1024, 42, 11, 1, false⟩, ⟨6421, 6453, 1024, 42, 10, 1, false⟩,
   ⟨6453, 6485, 1024, 42, 9, 1, false⟩, ⟨6485, 6549, 1024, 42, 11, 1, false⟩,
   ⟨6549, 6613, 1024, 42, 10, 1, false⟩, ⟨6613, 6677, 1024, 42, 9, 1, false⟩,
   ⟨6677, 6741, 1024, 42, 9, 1, false⟩, ⟨6741, 6805, 1024, 42, 9, 1, false⟩,
   ⟨6805, 6869, 1024, 42, 8, 1, false⟩, ⟨6869, 6933, 1024, 42, 8, 1, false⟩,
   ⟨6933, 6997, 1024, 42, 8, 1, false⟩, ⟨6997, 7125, 1024, 42, 10, 1, false⟩,
   ⟨7125, 7253, 1024, 42, 9, 1, false⟩, ⟨7253, 7381, 1024, 41, 9, 1, false⟩,
   ⟨7381, 7509, 1024, 41, 8, 1, false⟩, ⟨7509, 7637, 1024, 41, 8, 1, false⟩,
   ⟨7637, 7765, 1024, 41, 7, 1, false⟩, ⟨7765, 7893, 1024, 41, 7, 1, false⟩,
   ⟨7893, 8021, 1024, 41, 7, 1, false⟩, ⟨8021, 8149, 1024, 41, 7, 1, false⟩,
   ⟨8149, 8277, 1024, 41, 7, 1, false⟩, ⟨8277, 8405, 1024, 40, 7, 1, false⟩,
   ⟨8405, 8533, 1024, 40, 7, 1, false⟩, ⟨8533, 8661, 1024, 40, 7, 1, false⟩,
   ⟨8661, 8789, 1024, 40, 7, 1, false⟩, ⟨8789, 8917, 1024, 40, 7, 1, false⟩,
   ⟨8917, 9045, 1024, 40, 7, 1, false⟩, ⟨9045, 9173, 1024, 40, 7, 1, false⟩,
   ⟨9173, 9301, 1024, 40, 7, 1, false⟩, ⟨9301, 9429, 1024, 39, 7, 1, false⟩,
   ⟨9429, 9557, 1024, 39, 7, 1, false⟩, ⟨9557, 9685, 1024, 39, 7, 1, false⟩,
   ⟨9685, 9813, 1024, 39, 7, 1, false⟩, ⟨9813, 9941, 1024, 39, 7, 1, false⟩,
   ⟨9941, 10069, 1024, 39, 7, 1, false⟩, ⟨10069, 10197, 1024, 39, 7, 1, false⟩,
   ⟨10197, 10325, 1024, 39, 7, 1, false⟩, ⟨10325, 10453, 1024, 38, 7, 1, false⟩,
   ⟨10453, 10581, 1024, 38, 7, 1, false⟩, ⟨10581, 10709, 1024, 38, 7, 1, false⟩,
   ⟨10709, 10837, 1024, 38, 7, 1, false⟩, ⟨10837, 10965, 1024, 38, 7, 1, false⟩,
   ⟨10965, 11093, 1024, 38, 7, 1, false⟩, ⟨11093, 11221, 1024, 38, 7, 1, false⟩,
   ⟨11221, 11349, 1024, 38, 6, 1, false⟩, ⟨11349, 11477, 1024, 37, 6, 1, false⟩,
   ⟨11477, 11605, 1024, 37, 6, 1, false⟩, ⟨11605, 11733, 1024, 37, 6, 1, false⟩,
   ⟨11733, 11861, 1024, 37, 6, 1, false⟩, ⟨11861, 12117, 1024, 37, 9, 1, false⟩,
   ⟨12117, 12373, 1024, 37, 7, 1, false⟩, ⟨12373, 12629, 1024, 36, 7, 1, false⟩]
def pcp121_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨12629, 12885, 1024, 36, 7, 1, false⟩, ⟨12885, 13141, 1024, 36, 6, 1, false⟩,
   ⟨13141, 13397, 1024, 36, 6, 1, false⟩, ⟨13397, 13653, 1024, 35, 6, 1, false⟩,
   ⟨13653, 13909, 1024, 35, 5, 1, false⟩, ⟨13909, 14165, 1024, 35, 5, 1, false⟩,
   ⟨14165, 14421, 1024, 35, 5, 1, false⟩, ⟨14421, 14677, 1024, 34, 5, 1, false⟩,
   ⟨14677, 14933, 1024, 34, 5, 1, false⟩, ⟨14933, 15445, 1024, 34, 8, 1, false⟩,
   ⟨15445, 15957, 1024, 33, 7, 1, false⟩, ⟨15957, 16469, 1024, 33, 6, 1, false⟩,
   ⟨16469, 16981, 1024, 32, 5, 1, false⟩, ⟨16981, 17493, 1024, 32, 5, 1, false⟩,
   ⟨17493, 18005, 1024, 31, 5, 1, false⟩, ⟨18005, 18517, 1024, 31, 5, 1, false⟩,
   ⟨18517, 19029, 1024, 30, 5, 1, false⟩, ⟨19029, 19541, 1024, 30, 6, 0, false⟩,
   ⟨19541, 20053, 1024, 29, 5, 0, false⟩, ⟨20053, 20565, 1024, 29, 5, 0, false⟩,
   ⟨20565, 21589, 1024, 28, 7, 1, false⟩, ⟨21589, 22613, 1024, 27, 6, 1, false⟩,
   ⟨22613, 23637, 1024, 26, 6, 0, false⟩, ⟨23637, 24661, 1024, 25, 5, 0, false⟩,
   ⟨24661, 25685, 1024, 24, 5, 0, false⟩, ⟨25685, 26709, 1024, 23, 5, 0, false⟩,
   ⟨26709, 27733, 1024, 22, 5, 0, false⟩, ⟨27733, 28757, 1024, 21, 4, 0, false⟩,
   ⟨28757, 29781, 1024, 20, 4, 0, false⟩, ⟨29781, 30805, 1024, 19, 4, 0, false⟩,
   ⟨30805, 31829, 1024, 18, 4, 0, false⟩, ⟨31829, 33877, 1024, 17, 6, 1, false⟩,
   ⟨33877, 35925, 1024, 15, 6, 0, false⟩, ⟨35925, 37973, 1024, 13, 5, 0, false⟩,
   ⟨37973, 40021, 1024, 11, 5, 0, false⟩, ⟨40021, 42069, 1024, 9, 5, 0, false⟩,
   ⟨42069, 44117, 1024, 7, 4, 0, false⟩, ⟨44117, 46165, 1024, 5, 4, 0, false⟩,
   ⟨46165, 49152, 1024, 3, 3, 0, false⟩]
def pcp121_od4_s1_boxes : List OddFastBox :=
  pcp121_od4_s1_boxes_c0 ++ pcp121_od4_s1_boxes_c1
private theorem pcp121_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 4 48 1 49152 1024
      12629 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 4 48 1 49152 1024
      6263 1024 (pcp121_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_59 <|
  hr
private theorem pcp121_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 4 48 1 49152 1024
      12629 1024 pcp121_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od4_s1_98 <|
  checkOddSegFast_nil (by decide)
theorem pcp121_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 4 48 1 49152 1024
      6263 1024 pcp121_od4_s1_boxes = true :=
  pcp121_od4_s1_ok_s0 <|
  pcp121_od4_s1_ok_last

theorem pcp121_od4_s1 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 4
        6263 1024 49152 1024) :=
  pcp121_oddSeg 4 6263 1024 (by decide) 49152 1024 (by decide)
    pcp121_od4_s1_boxes rfl pcp121_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
