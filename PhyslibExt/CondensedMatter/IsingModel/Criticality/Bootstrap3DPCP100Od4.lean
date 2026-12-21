/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_od4_s0_0 :
    pcp100_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_1 :
    pcp100_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_2 :
    pcp100_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_3 :
    pcp100_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_4 :
    pcp100_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_5 :
    pcp100_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_6 :
    pcp100_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_7 :
    pcp100_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_8 :
    pcp100_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_9 :
    pcp100_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_10 :
    pcp100_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_11 :
    pcp100_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_12 :
    pcp100_odBoxOk 4
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_13 :
    pcp100_odBoxOk 4
      ⟨377, 378, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_14 :
    pcp100_odBoxOk 4
      ⟨1512, 1513, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_15 :
    pcp100_odBoxOk 4
      ⟨3026, 3027, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s0_16 :
    pcp100_odBoxOk 4
      ⟨6054, 6055, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
def pcp100_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨376, 377, 64, 43, 11, 1, false⟩, ⟨377, 378, 64, 43, 13, 1, false⟩,
   ⟨1512, 1513, 256, 49, 13, 1, false⟩, ⟨3026, 3027, 512, 49, 14, 1, false⟩,
   ⟨6054, 6055, 1024, 49, 16, 1, false⟩]
theorem pcp100_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 4 48 1 6055 1024 40 8 pcp100_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp100_od4_s0 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 4
        40 8 6055 1024) :=
  pcp100_oddSeg 4 40 8 (by decide) 6055 1024 (by decide)
    pcp100_od4_s0_boxes rfl pcp100_od4_s0_ok

theorem pcp100_od4_s1_0 :
    pcp100_odBoxOk 4
      ⟨6359, 6361, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_1 :
    pcp100_odBoxOk 4
      ⟨6361, 6365, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_2 :
    pcp100_odBoxOk 4
      ⟨6365, 6373, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_3 :
    pcp100_odBoxOk 4
      ⟨6373, 6389, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_4 :
    pcp100_odBoxOk 4
      ⟨6389, 6421, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_5 :
    pcp100_odBoxOk 4
      ⟨6421, 6453, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_6 :
    pcp100_odBoxOk 4
      ⟨6453, 6485, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_7 :
    pcp100_odBoxOk 4
      ⟨6485, 6549, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_8 :
    pcp100_odBoxOk 4
      ⟨6549, 6613, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_9 :
    pcp100_odBoxOk 4
      ⟨6613, 6677, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_10 :
    pcp100_odBoxOk 4
      ⟨6677, 6741, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_11 :
    pcp100_odBoxOk 4
      ⟨6741, 6805, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_12 :
    pcp100_odBoxOk 4
      ⟨6805, 6869, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_13 :
    pcp100_odBoxOk 4
      ⟨6869, 6933, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_14 :
    pcp100_odBoxOk 4
      ⟨6933, 6997, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_15 :
    pcp100_odBoxOk 4
      ⟨6997, 7125, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_16 :
    pcp100_odBoxOk 4
      ⟨7125, 7253, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_17 :
    pcp100_odBoxOk 4
      ⟨7253, 7381, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_18 :
    pcp100_odBoxOk 4
      ⟨7381, 7509, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_19 :
    pcp100_odBoxOk 4
      ⟨7509, 7637, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_20 :
    pcp100_odBoxOk 4
      ⟨7637, 7765, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_21 :
    pcp100_odBoxOk 4
      ⟨7765, 7893, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_22 :
    pcp100_odBoxOk 4
      ⟨7893, 8021, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_23 :
    pcp100_odBoxOk 4
      ⟨8021, 8149, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_24 :
    pcp100_odBoxOk 4
      ⟨8149, 8277, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_25 :
    pcp100_odBoxOk 4
      ⟨8277, 8405, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_26 :
    pcp100_odBoxOk 4
      ⟨8405, 8533, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_27 :
    pcp100_odBoxOk 4
      ⟨8533, 8661, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_28 :
    pcp100_odBoxOk 4
      ⟨8661, 8789, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_29 :
    pcp100_odBoxOk 4
      ⟨8789, 8917, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_30 :
    pcp100_odBoxOk 4
      ⟨8917, 9045, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_31 :
    pcp100_odBoxOk 4
      ⟨9045, 9173, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_32 :
    pcp100_odBoxOk 4
      ⟨9173, 9301, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_33 :
    pcp100_odBoxOk 4
      ⟨9301, 9429, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_34 :
    pcp100_odBoxOk 4
      ⟨9429, 9557, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_35 :
    pcp100_odBoxOk 4
      ⟨9557, 9685, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_36 :
    pcp100_odBoxOk 4
      ⟨9685, 9813, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_37 :
    pcp100_odBoxOk 4
      ⟨9813, 9941, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_38 :
    pcp100_odBoxOk 4
      ⟨9941, 10069, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_39 :
    pcp100_odBoxOk 4
      ⟨10069, 10197, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_40 :
    pcp100_odBoxOk 4
      ⟨10197, 10325, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_41 :
    pcp100_odBoxOk 4
      ⟨10325, 10453, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_42 :
    pcp100_odBoxOk 4
      ⟨10453, 10581, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_43 :
    pcp100_odBoxOk 4
      ⟨10581, 10709, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_44 :
    pcp100_odBoxOk 4
      ⟨10709, 10837, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_45 :
    pcp100_odBoxOk 4
      ⟨10837, 11093, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_46 :
    pcp100_odBoxOk 4
      ⟨11093, 11349, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_47 :
    pcp100_odBoxOk 4
      ⟨11349, 11605, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_48 :
    pcp100_odBoxOk 4
      ⟨11605, 11861, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_49 :
    pcp100_odBoxOk 4
      ⟨11861, 12117, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_50 :
    pcp100_odBoxOk 4
      ⟨12117, 12373, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_51 :
    pcp100_odBoxOk 4
      ⟨12373, 12629, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_52 :
    pcp100_odBoxOk 4
      ⟨12629, 12885, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_53 :
    pcp100_odBoxOk 4
      ⟨12885, 13141, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_54 :
    pcp100_odBoxOk 4
      ⟨13141, 13397, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_55 :
    pcp100_odBoxOk 4
      ⟨13397, 13653, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_56 :
    pcp100_odBoxOk 4
      ⟨13653, 13909, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_57 :
    pcp100_odBoxOk 4
      ⟨13909, 14165, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_58 :
    pcp100_odBoxOk 4
      ⟨14165, 14421, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_59 :
    pcp100_odBoxOk 4
      ⟨14421, 14677, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_60 :
    pcp100_odBoxOk 4
      ⟨14677, 14933, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_61 :
    pcp100_odBoxOk 4
      ⟨14933, 15189, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_62 :
    pcp100_odBoxOk 4
      ⟨15189, 15701, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_63 :
    pcp100_odBoxOk 4
      ⟨15701, 16213, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_64 :
    pcp100_odBoxOk 4
      ⟨16213, 16725, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_65 :
    pcp100_odBoxOk 4
      ⟨16725, 17237, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_66 :
    pcp100_odBoxOk 4
      ⟨17237, 17749, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_67 :
    pcp100_odBoxOk 4
      ⟨17749, 18261, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_68 :
    pcp100_odBoxOk 4
      ⟨18261, 18773, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_69 :
    pcp100_odBoxOk 4
      ⟨18773, 19285, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_70 :
    pcp100_odBoxOk 4
      ⟨19285, 19797, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_71 :
    pcp100_odBoxOk 4
      ⟨19797, 20309, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_72 :
    pcp100_odBoxOk 4
      ⟨20309, 20821, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_73 :
    pcp100_odBoxOk 4
      ⟨20821, 21333, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_74 :
    pcp100_odBoxOk 4
      ⟨21333, 21845, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_75 :
    pcp100_odBoxOk 4
      ⟨21845, 22869, 1024, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_76 :
    pcp100_odBoxOk 4
      ⟨22869, 23893, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_77 :
    pcp100_odBoxOk 4
      ⟨23893, 24917, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_78 :
    pcp100_odBoxOk 4
      ⟨24917, 25941, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_79 :
    pcp100_odBoxOk 4
      ⟨25941, 26965, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_80 :
    pcp100_odBoxOk 4
      ⟨26965, 27989, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_81 :
    pcp100_odBoxOk 4
      ⟨27989, 29013, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_82 :
    pcp100_odBoxOk 4
      ⟨29013, 30037, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_83 :
    pcp100_odBoxOk 4
      ⟨30037, 31061, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_84 :
    pcp100_odBoxOk 4
      ⟨31061, 32085, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_85 :
    pcp100_odBoxOk 4
      ⟨32085, 33109, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_86 :
    pcp100_odBoxOk 4
      ⟨33109, 34133, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_87 :
    pcp100_odBoxOk 4
      ⟨34133, 36181, 1024, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_88 :
    pcp100_odBoxOk 4
      ⟨36181, 38229, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_89 :
    pcp100_odBoxOk 4
      ⟨38229, 40277, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_90 :
    pcp100_odBoxOk 4
      ⟨40277, 42325, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_91 :
    pcp100_odBoxOk 4
      ⟨42325, 44373, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_92 :
    pcp100_odBoxOk 4
      ⟨44373, 46421, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od4_s1_93 :
    pcp100_odBoxOk 4
      ⟨46421, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp100_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6359, 6361, 1024, 48, 18, 2, false⟩, ⟨6361, 6365, 1024, 48, 13, 1, false⟩,
   ⟨6365, 6373, 1024, 42, 12, 1, false⟩, ⟨6373, 6389, 1024, 42, 12, 1, false⟩,
   ⟨6389, 6421, 1024, 42, 12, 1, false⟩, ⟨6421, 6453, 1024, 42, 11, 1, false⟩,
   ⟨6453, 6485, 1024, 42, 10, 1, false⟩, ⟨6485, 6549, 1024, 42, 13, 1, false⟩,
   ⟨6549, 6613, 1024, 42, 10, 1, false⟩, ⟨6613, 6677, 1024, 42, 9, 1, false⟩,
   ⟨6677, 6741, 1024, 42, 9, 1, false⟩, ⟨6741, 6805, 1024, 42, 8, 1, false⟩,
   ⟨6805, 6869, 1024, 42, 8, 1, false⟩, ⟨6869, 6933, 1024, 42, 8, 1, false⟩,
   ⟨6933, 6997, 1024, 42, 7, 1, false⟩, ⟨6997, 7125, 1024, 42, 10, 1, false⟩,
   ⟨7125, 7253, 1024, 42, 9, 1, false⟩, ⟨7253, 7381, 1024, 41, 8, 1, false⟩,
   ⟨7381, 7509, 1024, 41, 8, 1, false⟩, ⟨7509, 7637, 1024, 41, 7, 1, false⟩,
   ⟨7637, 7765, 1024, 41, 7, 1, false⟩, ⟨7765, 7893, 1024, 41, 7, 1, false⟩,
   ⟨7893, 8021, 1024, 41, 7, 1, false⟩, ⟨8021, 8149, 1024, 41, 7, 1, false⟩,
   ⟨8149, 8277, 1024, 41, 7, 1, false⟩, ⟨8277, 8405, 1024, 40, 7, 1, false⟩,
   ⟨8405, 8533, 1024, 40, 7, 1, false⟩, ⟨8533, 8661, 1024, 40, 7, 1, false⟩,
   ⟨8661, 8789, 1024, 40, 7, 1, false⟩, ⟨8789, 8917, 1024, 40, 7, 1, false⟩,
   ⟨8917, 9045, 1024, 40, 7, 1, false⟩, ⟨9045, 9173, 1024, 40, 7, 1, false⟩,
   ⟨9173, 9301, 1024, 40, 6, 1, false⟩, ⟨9301, 9429, 1024, 39, 6, 1, false⟩,
   ⟨9429, 9557, 1024, 39, 6, 1, false⟩, ⟨9557, 9685, 1024, 39, 6, 1, false⟩,
   ⟨9685, 9813, 1024, 39, 6, 1, false⟩, ⟨9813, 9941, 1024, 39, 6, 1, false⟩,
   ⟨9941, 10069, 1024, 39, 6, 1, false⟩, ⟨10069, 10197, 1024, 39, 6, 1, false⟩,
   ⟨10197, 10325, 1024, 39, 6, 1, false⟩, ⟨10325, 10453, 1024, 38, 6, 1, false⟩,
   ⟨10453, 10581, 1024, 38, 6, 1, false⟩, ⟨10581, 10709, 1024, 38, 6, 1, false⟩,
   ⟨10709, 10837, 1024, 38, 5, 1, false⟩, ⟨10837, 11093, 1024, 38, 9, 1, false⟩,
   ⟨11093, 11349, 1024, 38, 8, 1, false⟩, ⟨11349, 11605, 1024, 37, 7, 1, false⟩,
   ⟨11605, 11861, 1024, 37, 7, 1, false⟩, ⟨11861, 12117, 1024, 37, 7, 1, false⟩,
   ⟨12117, 12373, 1024, 37, 7, 1, false⟩, ⟨12373, 12629, 1024, 36, 6, 1, false⟩,
   ⟨12629, 12885, 1024, 36, 6, 1, false⟩, ⟨12885, 13141, 1024, 36, 6, 1, false⟩,
   ⟨13141, 13397, 1024, 36, 5, 1, false⟩, ⟨13397, 13653, 1024, 35, 5, 1, false⟩,
   ⟨13653, 13909, 1024, 35, 5, 1, false⟩, ⟨13909, 14165, 1024, 35, 5, 1, false⟩,
   ⟨14165, 14421, 1024, 35, 5, 1, false⟩, ⟨14421, 14677, 1024, 34, 5, 1, false⟩]
def pcp100_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨14677, 14933, 1024, 34, 5, 1, false⟩, ⟨14933, 15189, 1024, 34, 5, 1, false⟩,
   ⟨15189, 15701, 1024, 34, 8, 1, false⟩, ⟨15701, 16213, 1024, 33, 6, 1, false⟩,
   ⟨16213, 16725, 1024, 33, 6, 1, false⟩, ⟨16725, 17237, 1024, 32, 5, 1, false⟩,
   ⟨17237, 17749, 1024, 32, 5, 1, false⟩, ⟨17749, 18261, 1024, 31, 5, 1, false⟩,
   ⟨18261, 18773, 1024, 31, 5, 1, false⟩, ⟨18773, 19285, 1024, 30, 5, 1, false⟩,
   ⟨19285, 19797, 1024, 30, 5, 1, false⟩, ⟨19797, 20309, 1024, 29, 5, 1, false⟩,
   ⟨20309, 20821, 1024, 29, 4, 1, false⟩, ⟨20821, 21333, 1024, 28, 4, 1, false⟩,
   ⟨21333, 21845, 1024, 28, 6, 0, false⟩, ⟨21845, 22869, 1024, 27, 7, 1, false⟩,
   ⟨22869, 23893, 1024, 26, 5, 1, false⟩, ⟨23893, 24917, 1024, 25, 5, 1, false⟩,
   ⟨24917, 25941, 1024, 24, 6, 0, false⟩, ⟨25941, 26965, 1024, 23, 5, 0, false⟩,
   ⟨26965, 27989, 1024, 22, 5, 0, false⟩, ⟨27989, 29013, 1024, 21, 5, 0, false⟩,
   ⟨29013, 30037, 1024, 20, 5, 0, false⟩, ⟨30037, 31061, 1024, 19, 4, 0, false⟩,
   ⟨31061, 32085, 1024, 18, 4, 0, false⟩, ⟨32085, 33109, 1024, 17, 4, 0, false⟩,
   ⟨33109, 34133, 1024, 16, 4, 0, false⟩, ⟨34133, 36181, 1024, 15, 7, 1, false⟩,
   ⟨36181, 38229, 1024, 13, 6, 0, false⟩, ⟨38229, 40277, 1024, 11, 5, 0, false⟩,
   ⟨40277, 42325, 1024, 9, 5, 0, false⟩, ⟨42325, 44373, 1024, 7, 5, 0, false⟩,
   ⟨44373, 46421, 1024, 5, 4, 0, false⟩, ⟨46421, 49152, 1024, 3, 3, 0, false⟩]
def pcp100_od4_s1_boxes : List OddFastBox :=
  pcp100_od4_s1_boxes_c0 ++ pcp100_od4_s1_boxes_c1
private theorem pcp100_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 4 48 1 49152 1024
      14677 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 4 48 1 49152 1024
      6359 1024 (pcp100_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_59 <|
  hr
private theorem pcp100_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 4 48 1 49152 1024
      14677 1024 pcp100_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od4_s1_93 <|
  checkOddSegFast_nil (by decide)
theorem pcp100_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 4 48 1 49152 1024
      6359 1024 pcp100_od4_s1_boxes = true :=
  pcp100_od4_s1_ok_s0 <|
  pcp100_od4_s1_ok_last

theorem pcp100_od4_s1 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 4
        6359 1024 49152 1024) :=
  pcp100_oddSeg 4 6359 1024 (by decide) 49152 1024 (by decide)
    pcp100_od4_s1_boxes rfl pcp100_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
