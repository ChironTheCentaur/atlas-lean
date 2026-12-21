/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP037Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[1311/1000,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp037_od2_s0_0 :
    pcp037_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_1 :
    pcp037_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_2 :
    pcp037_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_3 :
    pcp037_odBoxOk 2
      ⟨102, 103, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_4 :
    pcp037_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_5 :
    pcp037_odBoxOk 2
      ⟨208, 209, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_6 :
    pcp037_odBoxOk 2
      ⟨836, 837, 256, 51, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_7 :
    pcp037_odBoxOk 2
      ⟨1674, 1675, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp037_od2_s0_8 :
    pcp037_odBoxOk 2
      ⟨3350, 3351, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp037_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 13, 1, true⟩,
   ⟨102, 103, 32, 45, 12, 1, true⟩, ⟨103, 104, 32, 45, 13, 1, true⟩,
   ⟨208, 209, 64, 45, 15, 1, true⟩, ⟨836, 837, 256, 51, 13, 4, true⟩,
   ⟨1674, 1675, 512, 51, 14, 4, true⟩, ⟨3350, 3351, 1024, 51, 15, 4, true⟩]
theorem pcp037_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp037_pPos pcp037_pNeg pcp037_pPosCol pcp037_pNegCol
      2585 2592 6555 6600 5000 2 48 1 3351 1024 48 16 pcp037_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp037_od2_s0 :
    OnRect 2585 2592 6555 6600 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp037_alpha 48 1 2
        48 16 3351 1024) :=
  pcp037_oddSeg 2 48 16 (by decide) 3351 1024 (by decide)
    pcp037_od2_s0_boxes rfl pcp037_od2_s0_ok

theorem pcp037_od2_s1_0 :
    pcp037_odBoxOk 2
      ⟨5143, 5145, 1024, 49, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_1 :
    pcp037_odBoxOk 2
      ⟨5145, 5149, 1024, 49, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_2 :
    pcp037_odBoxOk 2
      ⟨5149, 5157, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_3 :
    pcp037_odBoxOk 2
      ⟨5157, 5173, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_4 :
    pcp037_odBoxOk 2
      ⟨5173, 5205, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_5 :
    pcp037_odBoxOk 2
      ⟨5205, 5237, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_6 :
    pcp037_odBoxOk 2
      ⟨5237, 5269, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_7 :
    pcp037_odBoxOk 2
      ⟨5269, 5333, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_8 :
    pcp037_odBoxOk 2
      ⟨5333, 5397, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_9 :
    pcp037_odBoxOk 2
      ⟨5397, 5461, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_10 :
    pcp037_odBoxOk 2
      ⟨5461, 5525, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_11 :
    pcp037_odBoxOk 2
      ⟨5525, 5589, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_12 :
    pcp037_odBoxOk 2
      ⟨5589, 5653, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_13 :
    pcp037_odBoxOk 2
      ⟨5653, 5717, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_14 :
    pcp037_odBoxOk 2
      ⟨5717, 5845, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_15 :
    pcp037_odBoxOk 2
      ⟨5845, 5973, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_16 :
    pcp037_odBoxOk 2
      ⟨5973, 6101, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_17 :
    pcp037_odBoxOk 2
      ⟨6101, 6229, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_18 :
    pcp037_odBoxOk 2
      ⟨6229, 6357, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_19 :
    pcp037_odBoxOk 2
      ⟨6357, 6485, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_20 :
    pcp037_odBoxOk 2
      ⟨6485, 6613, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_21 :
    pcp037_odBoxOk 2
      ⟨6613, 6741, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_22 :
    pcp037_odBoxOk 2
      ⟨6741, 6869, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_23 :
    pcp037_odBoxOk 2
      ⟨6869, 6997, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_24 :
    pcp037_odBoxOk 2
      ⟨6997, 7253, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_25 :
    pcp037_odBoxOk 2
      ⟨7253, 7509, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_26 :
    pcp037_odBoxOk 2
      ⟨7509, 7765, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_27 :
    pcp037_odBoxOk 2
      ⟨7765, 8021, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_28 :
    pcp037_odBoxOk 2
      ⟨8021, 8277, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_29 :
    pcp037_odBoxOk 2
      ⟨8277, 8533, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_30 :
    pcp037_odBoxOk 2
      ⟨8533, 8789, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_31 :
    pcp037_odBoxOk 2
      ⟨8789, 9045, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_32 :
    pcp037_odBoxOk 2
      ⟨9045, 9301, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_33 :
    pcp037_odBoxOk 2
      ⟨9301, 9557, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_34 :
    pcp037_odBoxOk 2
      ⟨9557, 9813, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_35 :
    pcp037_odBoxOk 2
      ⟨9813, 10069, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_36 :
    pcp037_odBoxOk 2
      ⟨10069, 10581, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_37 :
    pcp037_odBoxOk 2
      ⟨10581, 11093, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_38 :
    pcp037_odBoxOk 2
      ⟨11093, 11605, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_39 :
    pcp037_odBoxOk 2
      ⟨11605, 12117, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_40 :
    pcp037_odBoxOk 2
      ⟨12117, 12629, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_41 :
    pcp037_odBoxOk 2
      ⟨12629, 13141, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_42 :
    pcp037_odBoxOk 2
      ⟨13141, 13653, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_43 :
    pcp037_odBoxOk 2
      ⟨13653, 14165, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_44 :
    pcp037_odBoxOk 2
      ⟨14165, 14677, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_45 :
    pcp037_odBoxOk 2
      ⟨14677, 15189, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_46 :
    pcp037_odBoxOk 2
      ⟨15189, 15701, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_47 :
    pcp037_odBoxOk 2
      ⟨15701, 16725, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_48 :
    pcp037_odBoxOk 2
      ⟨16725, 17749, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_49 :
    pcp037_odBoxOk 2
      ⟨17749, 18773, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_50 :
    pcp037_odBoxOk 2
      ⟨18773, 19797, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_51 :
    pcp037_odBoxOk 2
      ⟨19797, 20821, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_52 :
    pcp037_odBoxOk 2
      ⟨20821, 21845, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_53 :
    pcp037_odBoxOk 2
      ⟨21845, 22869, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_54 :
    pcp037_odBoxOk 2
      ⟨22869, 23893, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_55 :
    pcp037_odBoxOk 2
      ⟨23893, 25941, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_56 :
    pcp037_odBoxOk 2
      ⟨25941, 27989, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_57 :
    pcp037_odBoxOk 2
      ⟨27989, 30037, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_58 :
    pcp037_odBoxOk 2
      ⟨30037, 32085, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_59 :
    pcp037_odBoxOk 2
      ⟨32085, 34133, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_60 :
    pcp037_odBoxOk 2
      ⟨34133, 36181, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_61 :
    pcp037_odBoxOk 2
      ⟨36181, 38229, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_62 :
    pcp037_odBoxOk 2
      ⟨38229, 40277, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_63 :
    pcp037_odBoxOk 2
      ⟨40277, 44373, 1024, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_64 :
    pcp037_odBoxOk 2
      ⟨44373, 48469, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp037_od2_s1_65 :
    pcp037_odBoxOk 2
      ⟨48469, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp037_od2_s1_boxes : List OddFastBox :=
  [⟨5143, 5145, 1024, 49, 12, 1, false⟩, ⟨5145, 5149, 1024, 49, 12, 1, false⟩,
   ⟨5149, 5157, 1024, 43, 12, 1, false⟩, ⟨5157, 5173, 1024, 43, 12, 1, false⟩,
   ⟨5173, 5205, 1024, 43, 12, 1, false⟩, ⟨5205, 5237, 1024, 43, 11, 1, false⟩,
   ⟨5237, 5269, 1024, 43, 11, 1, false⟩, ⟨5269, 5333, 1024, 43, 12, 1, false⟩,
   ⟨5333, 5397, 1024, 43, 11, 1, false⟩, ⟨5397, 5461, 1024, 43, 10, 1, false⟩,
   ⟨5461, 5525, 1024, 43, 10, 1, false⟩, ⟨5525, 5589, 1024, 43, 9, 1, false⟩,
   ⟨5589, 5653, 1024, 43, 9, 1, false⟩, ⟨5653, 5717, 1024, 43, 9, 1, false⟩,
   ⟨5717, 5845, 1024, 43, 11, 1, false⟩, ⟨5845, 5973, 1024, 43, 9, 1, false⟩,
   ⟨5973, 6101, 1024, 43, 9, 1, false⟩, ⟨6101, 6229, 1024, 43, 9, 1, false⟩,
   ⟨6229, 6357, 1024, 42, 8, 1, false⟩, ⟨6357, 6485, 1024, 42, 8, 1, false⟩,
   ⟨6485, 6613, 1024, 42, 7, 1, false⟩, ⟨6613, 6741, 1024, 42, 7, 1, false⟩,
   ⟨6741, 6869, 1024, 42, 7, 1, false⟩, ⟨6869, 6997, 1024, 42, 7, 1, false⟩,
   ⟨6997, 7253, 1024, 42, 9, 1, false⟩, ⟨7253, 7509, 1024, 41, 8, 1, false⟩,
   ⟨7509, 7765, 1024, 41, 7, 1, false⟩, ⟨7765, 8021, 1024, 41, 7, 1, false⟩,
   ⟨8021, 8277, 1024, 41, 7, 1, false⟩, ⟨8277, 8533, 1024, 40, 7, 1, false⟩,
   ⟨8533, 8789, 1024, 40, 6, 1, false⟩, ⟨8789, 9045, 1024, 40, 6, 1, false⟩,
   ⟨9045, 9301, 1024, 40, 6, 1, false⟩, ⟨9301, 9557, 1024, 39, 6, 1, false⟩,
   ⟨9557, 9813, 1024, 39, 6, 1, false⟩, ⟨9813, 10069, 1024, 39, 5, 1, false⟩,
   ⟨10069, 10581, 1024, 39, 8, 1, false⟩, ⟨10581, 11093, 1024, 38, 7, 1, false⟩,
   ⟨11093, 11605, 1024, 38, 7, 1, false⟩, ⟨11605, 12117, 1024, 37, 6, 1, false⟩,
   ⟨12117, 12629, 1024, 37, 6, 1, false⟩, ⟨12629, 13141, 1024, 36, 6, 1, false⟩,
   ⟨13141, 13653, 1024, 36, 5, 1, false⟩, ⟨13653, 14165, 1024, 35, 5, 1, false⟩,
   ⟨14165, 14677, 1024, 35, 5, 1, false⟩, ⟨14677, 15189, 1024, 34, 5, 1, false⟩,
   ⟨15189, 15701, 1024, 34, 5, 1, false⟩, ⟨15701, 16725, 1024, 33, 7, 1, false⟩,
   ⟨16725, 17749, 1024, 32, 6, 1, false⟩, ⟨17749, 18773, 1024, 31, 5, 1, false⟩,
   ⟨18773, 19797, 1024, 30, 5, 1, false⟩, ⟨19797, 20821, 1024, 29, 6, 0, false⟩,
   ⟨20821, 21845, 1024, 28, 5, 0, false⟩, ⟨21845, 22869, 1024, 27, 5, 0, false⟩,
   ⟨22869, 23893, 1024, 26, 5, 0, false⟩, ⟨23893, 25941, 1024, 25, 7, 1, false⟩,
   ⟨25941, 27989, 1024, 23, 6, 0, false⟩, ⟨27989, 30037, 1024, 21, 5, 0, false⟩,
   ⟨30037, 32085, 1024, 19, 5, 0, false⟩, ⟨32085, 34133, 1024, 17, 5, 0, false⟩,
   ⟨34133, 36181, 1024, 15, 5, 0, false⟩, ⟨36181, 38229, 1024, 13, 4, 0, false⟩,
   ⟨38229, 40277, 1024, 11, 4, 0, false⟩, ⟨40277, 44373, 1024, 9, 7, 0, false⟩,
   ⟨44373, 48469, 1024, 5, 5, 0, false⟩, ⟨48469, 49152, 1024, 1, 1, 0, false⟩]
theorem pcp037_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp037_pPos pcp037_pNeg pcp037_pPosCol pcp037_pNegCol
      2585 2592 6555 6600 5000 2 48 1 49152 1024 5143 1024 pcp037_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp037_od2_s1_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp037_od2_s1 :
    OnRect 2585 2592 6555 6600 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp037_alpha 48 1 2
        5143 1024 49152 1024) :=
  pcp037_oddSeg 2 5143 1024 (by decide) 49152 1024 (by decide)
    pcp037_od2_s1_boxes rfl pcp037_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
