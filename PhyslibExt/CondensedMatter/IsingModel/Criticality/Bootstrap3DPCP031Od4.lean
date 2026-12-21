/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP031Core

/-!
# Parent Odd Continuum Chunk 4 for `[5177/10000,324/625]x[2797/2000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp031_od4_s0_0 :
    pcp031_odBoxOk 4
      ⟨80, 81, 16, 43, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_1 :
    pcp031_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_2 :
    pcp031_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_3 :
    pcp031_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_4 :
    pcp031_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_5 :
    pcp031_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_6 :
    pcp031_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_7 :
    pcp031_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_8 :
    pcp031_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_9 :
    pcp031_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_10 :
    pcp031_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_11 :
    pcp031_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_12 :
    pcp031_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_13 :
    pcp031_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_14 :
    pcp031_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_15 :
    pcp031_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_16 :
    pcp031_odBoxOk 4
      ⟨193, 194, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_17 :
    pcp031_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_18 :
    pcp031_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_19 :
    pcp031_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_20 :
    pcp031_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_21 :
    pcp031_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_22 :
    pcp031_odBoxOk 4
      ⟨1568, 1569, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_23 :
    pcp031_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_24 :
    pcp031_odBoxOk 4
      ⟨1570, 1571, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s0_25 :
    pcp031_odBoxOk 4
      ⟨6284, 6285, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
def pcp031_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 14, 4, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨41, 42, 8, 43, 12, 4, true⟩,
   ⟨42, 43, 8, 43, 11, 1, true⟩, ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨92, 93, 16, 43, 11, 1, false⟩, ⟨93, 94, 16, 43, 12, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 10, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 11, 1, false⟩,
   ⟨192, 193, 32, 42, 12, 1, false⟩, ⟨193, 194, 32, 42, 14, 1, false⟩,
   ⟨388, 389, 64, 42, 12, 1, false⟩, ⟨389, 390, 64, 42, 13, 1, false⟩,
   ⟨390, 391, 64, 42, 14, 1, false⟩, ⟨782, 783, 128, 42, 13, 1, false⟩,
   ⟨783, 784, 128, 42, 14, 1, false⟩, ⟨1568, 1569, 256, 48, 14, 1, false⟩,
   ⟨1569, 1570, 256, 48, 15, 1, false⟩, ⟨1570, 1571, 256, 48, 17, 1, false⟩,
   ⟨6284, 6285, 1024, 48, 17, 1, false⟩]
theorem pcp031_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 4 48 1 6285 1024 80 16 pcp031_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od4_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 4
        80 16 6285 1024) :=
  pcp031_oddSeg 4 80 16 (by decide) 6285 1024 (by decide)
    pcp031_od4_s0_boxes rfl pcp031_od4_s0_ok

theorem pcp031_od4_s1_0 :
    pcp031_odBoxOk 4
      ⟨6301, 6303, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_1 :
    pcp031_odBoxOk 4
      ⟨6303, 6307, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_2 :
    pcp031_odBoxOk 4
      ⟨6307, 6315, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_3 :
    pcp031_odBoxOk 4
      ⟨6315, 6323, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_4 :
    pcp031_odBoxOk 4
      ⟨6323, 6339, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_5 :
    pcp031_odBoxOk 4
      ⟨6339, 6355, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_6 :
    pcp031_odBoxOk 4
      ⟨6355, 6371, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_7 :
    pcp031_odBoxOk 4
      ⟨6371, 6403, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_8 :
    pcp031_odBoxOk 4
      ⟨6403, 6435, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_9 :
    pcp031_odBoxOk 4
      ⟨6435, 6467, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_10 :
    pcp031_odBoxOk 4
      ⟨6467, 6499, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_11 :
    pcp031_odBoxOk 4
      ⟨6499, 6531, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_12 :
    pcp031_odBoxOk 4
      ⟨6531, 6595, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_13 :
    pcp031_odBoxOk 4
      ⟨6595, 6659, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_14 :
    pcp031_odBoxOk 4
      ⟨6659, 6723, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_15 :
    pcp031_odBoxOk 4
      ⟨6723, 6787, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_16 :
    pcp031_odBoxOk 4
      ⟨6787, 6851, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_17 :
    pcp031_odBoxOk 4
      ⟨6851, 6915, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_18 :
    pcp031_odBoxOk 4
      ⟨6915, 6979, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_19 :
    pcp031_odBoxOk 4
      ⟨6979, 7043, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_20 :
    pcp031_odBoxOk 4
      ⟨7043, 7171, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_21 :
    pcp031_odBoxOk 4
      ⟨7171, 7299, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_22 :
    pcp031_odBoxOk 4
      ⟨7299, 7427, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_23 :
    pcp031_odBoxOk 4
      ⟨7427, 7555, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_24 :
    pcp031_odBoxOk 4
      ⟨7555, 7683, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_25 :
    pcp031_odBoxOk 4
      ⟨7683, 7811, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_26 :
    pcp031_odBoxOk 4
      ⟨7811, 7939, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_27 :
    pcp031_odBoxOk 4
      ⟨7939, 8067, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_28 :
    pcp031_odBoxOk 4
      ⟨8067, 8195, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_29 :
    pcp031_odBoxOk 4
      ⟨8195, 8323, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_30 :
    pcp031_odBoxOk 4
      ⟨8323, 8451, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_31 :
    pcp031_odBoxOk 4
      ⟨8451, 8579, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_32 :
    pcp031_odBoxOk 4
      ⟨8579, 8707, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_33 :
    pcp031_odBoxOk 4
      ⟨8707, 8835, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_34 :
    pcp031_odBoxOk 4
      ⟨8835, 8963, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_35 :
    pcp031_odBoxOk 4
      ⟨8963, 9091, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_36 :
    pcp031_odBoxOk 4
      ⟨9091, 9219, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_37 :
    pcp031_odBoxOk 4
      ⟨9219, 9347, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_38 :
    pcp031_odBoxOk 4
      ⟨9347, 9475, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_39 :
    pcp031_odBoxOk 4
      ⟨9475, 9603, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_40 :
    pcp031_odBoxOk 4
      ⟨9603, 9731, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_41 :
    pcp031_odBoxOk 4
      ⟨9731, 9859, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_42 :
    pcp031_odBoxOk 4
      ⟨9859, 9987, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_43 :
    pcp031_odBoxOk 4
      ⟨9987, 10115, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_44 :
    pcp031_odBoxOk 4
      ⟨10115, 10243, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_45 :
    pcp031_odBoxOk 4
      ⟨10243, 10371, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_46 :
    pcp031_odBoxOk 4
      ⟨10371, 10435, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_47 :
    pcp031_odBoxOk 4
      ⟨10435, 10499, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_48 :
    pcp031_odBoxOk 4
      ⟨10499, 10563, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_49 :
    pcp031_odBoxOk 4
      ⟨10563, 10627, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_50 :
    pcp031_odBoxOk 4
      ⟨10627, 10691, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_51 :
    pcp031_odBoxOk 4
      ⟨10691, 10755, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_52 :
    pcp031_odBoxOk 4
      ⟨10755, 10819, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_53 :
    pcp031_odBoxOk 4
      ⟨10819, 10883, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_54 :
    pcp031_odBoxOk 4
      ⟨10883, 10947, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_55 :
    pcp031_odBoxOk 4
      ⟨10947, 11011, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_56 :
    pcp031_odBoxOk 4
      ⟨11011, 11075, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_57 :
    pcp031_odBoxOk 4
      ⟨11075, 11139, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_58 :
    pcp031_odBoxOk 4
      ⟨11139, 11203, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_59 :
    pcp031_odBoxOk 4
      ⟨11203, 11267, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_60 :
    pcp031_odBoxOk 4
      ⟨11267, 11331, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_61 :
    pcp031_odBoxOk 4
      ⟨11331, 11395, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_62 :
    pcp031_odBoxOk 4
      ⟨11395, 11459, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_63 :
    pcp031_odBoxOk 4
      ⟨11459, 11523, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_64 :
    pcp031_odBoxOk 4
      ⟨11523, 11587, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_65 :
    pcp031_odBoxOk 4
      ⟨11587, 11715, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_66 :
    pcp031_odBoxOk 4
      ⟨11715, 11843, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_67 :
    pcp031_odBoxOk 4
      ⟨11843, 11971, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_68 :
    pcp031_odBoxOk 4
      ⟨11971, 12099, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_69 :
    pcp031_odBoxOk 4
      ⟨12099, 12227, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_70 :
    pcp031_odBoxOk 4
      ⟨12227, 12355, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_71 :
    pcp031_odBoxOk 4
      ⟨12355, 12483, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_72 :
    pcp031_odBoxOk 4
      ⟨12483, 12611, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_73 :
    pcp031_odBoxOk 4
      ⟨12611, 12867, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_74 :
    pcp031_odBoxOk 4
      ⟨12867, 13123, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_75 :
    pcp031_odBoxOk 4
      ⟨13123, 13379, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_76 :
    pcp031_odBoxOk 4
      ⟨13379, 13635, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_77 :
    pcp031_odBoxOk 4
      ⟨13635, 13891, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_78 :
    pcp031_odBoxOk 4
      ⟨13891, 14147, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_79 :
    pcp031_odBoxOk 4
      ⟨14147, 14403, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_80 :
    pcp031_odBoxOk 4
      ⟨14403, 14659, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_81 :
    pcp031_odBoxOk 4
      ⟨14659, 14915, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_82 :
    pcp031_odBoxOk 4
      ⟨14915, 15427, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_83 :
    pcp031_odBoxOk 4
      ⟨15427, 15939, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_84 :
    pcp031_odBoxOk 4
      ⟨15939, 16451, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_85 :
    pcp031_odBoxOk 4
      ⟨16451, 16963, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_86 :
    pcp031_odBoxOk 4
      ⟨16963, 17475, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_87 :
    pcp031_odBoxOk 4
      ⟨17475, 17987, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_88 :
    pcp031_odBoxOk 4
      ⟨17987, 18499, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_89 :
    pcp031_odBoxOk 4
      ⟨18499, 19011, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_90 :
    pcp031_odBoxOk 4
      ⟨19011, 19523, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_91 :
    pcp031_odBoxOk 4
      ⟨19523, 20035, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_92 :
    pcp031_odBoxOk 4
      ⟨20035, 21059, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_93 :
    pcp031_odBoxOk 4
      ⟨21059, 22083, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_94 :
    pcp031_odBoxOk 4
      ⟨22083, 23107, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_95 :
    pcp031_odBoxOk 4
      ⟨23107, 24131, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_96 :
    pcp031_odBoxOk 4
      ⟨24131, 25155, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_97 :
    pcp031_odBoxOk 4
      ⟨25155, 26179, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_98 :
    pcp031_odBoxOk 4
      ⟨26179, 27203, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_99 :
    pcp031_odBoxOk 4
      ⟨27203, 28227, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_100 :
    pcp031_odBoxOk 4
      ⟨28227, 29251, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_101 :
    pcp031_odBoxOk 4
      ⟨29251, 30275, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_102 :
    pcp031_odBoxOk 4
      ⟨30275, 32323, 1024, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_103 :
    pcp031_odBoxOk 4
      ⟨32323, 34371, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_104 :
    pcp031_odBoxOk 4
      ⟨34371, 36419, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_105 :
    pcp031_odBoxOk 4
      ⟨36419, 38467, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_106 :
    pcp031_odBoxOk 4
      ⟨38467, 40515, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_107 :
    pcp031_odBoxOk 4
      ⟨40515, 42563, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_108 :
    pcp031_odBoxOk 4
      ⟨42563, 44611, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_109 :
    pcp031_odBoxOk 4
      ⟨44611, 46659, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od4_s1_110 :
    pcp031_odBoxOk 4
      ⟨46659, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp031_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6301, 6303, 1024, 48, 14, 1, false⟩, ⟨6303, 6307, 1024, 48, 14, 1, false⟩,
   ⟨6307, 6315, 1024, 42, 14, 1, false⟩, ⟨6315, 6323, 1024, 42, 13, 1, false⟩,
   ⟨6323, 6339, 1024, 42, 14, 1, false⟩, ⟨6339, 6355, 1024, 42, 13, 1, false⟩,
   ⟨6355, 6371, 1024, 42, 12, 1, false⟩, ⟨6371, 6403, 1024, 42, 14, 1, false⟩,
   ⟨6403, 6435, 1024, 42, 12, 1, false⟩, ⟨6435, 6467, 1024, 42, 11, 1, false⟩,
   ⟨6467, 6499, 1024, 42, 11, 1, false⟩, ⟨6499, 6531, 1024, 42, 10, 1, false⟩,
   ⟨6531, 6595, 1024, 42, 12, 1, false⟩, ⟨6595, 6659, 1024, 42, 11, 1, false⟩,
   ⟨6659, 6723, 1024, 42, 10, 1, false⟩, ⟨6723, 6787, 1024, 42, 9, 1, false⟩,
   ⟨6787, 6851, 1024, 42, 9, 1, false⟩, ⟨6851, 6915, 1024, 42, 9, 1, false⟩,
   ⟨6915, 6979, 1024, 42, 9, 1, false⟩, ⟨6979, 7043, 1024, 42, 8, 1, false⟩,
   ⟨7043, 7171, 1024, 42, 10, 1, false⟩, ⟨7171, 7299, 1024, 41, 9, 1, false⟩,
   ⟨7299, 7427, 1024, 41, 9, 1, false⟩, ⟨7427, 7555, 1024, 41, 9, 1, false⟩,
   ⟨7555, 7683, 1024, 41, 8, 1, false⟩, ⟨7683, 7811, 1024, 41, 8, 1, false⟩,
   ⟨7811, 7939, 1024, 41, 8, 1, false⟩, ⟨7939, 8067, 1024, 41, 8, 1, false⟩,
   ⟨8067, 8195, 1024, 41, 8, 1, false⟩, ⟨8195, 8323, 1024, 40, 8, 1, false⟩,
   ⟨8323, 8451, 1024, 40, 8, 1, false⟩, ⟨8451, 8579, 1024, 40, 7, 1, false⟩,
   ⟨8579, 8707, 1024, 40, 7, 1, false⟩, ⟨8707, 8835, 1024, 40, 7, 1, false⟩,
   ⟨8835, 8963, 1024, 40, 7, 1, false⟩, ⟨8963, 9091, 1024, 40, 7, 1, false⟩,
   ⟨9091, 9219, 1024, 40, 7, 1, false⟩, ⟨9219, 9347, 1024, 39, 8, 1, false⟩,
   ⟨9347, 9475, 1024, 39, 8, 1, false⟩, ⟨9475, 9603, 1024, 39, 8, 1, false⟩,
   ⟨9603, 9731, 1024, 39, 8, 1, false⟩, ⟨9731, 9859, 1024, 39, 8, 1, false⟩,
   ⟨9859, 9987, 1024, 39, 8, 1, false⟩, ⟨9987, 10115, 1024, 39, 9, 1, false⟩,
   ⟨10115, 10243, 1024, 39, 9, 1, false⟩, ⟨10243, 10371, 1024, 38, 11, 1, false⟩,
   ⟨10371, 10435, 1024, 38, 8, 1, false⟩, ⟨10435, 10499, 1024, 38, 8, 1, false⟩,
   ⟨10499, 10563, 1024, 38, 8, 1, false⟩, ⟨10563, 10627, 1024, 38, 8, 1, false⟩,
   ⟨10627, 10691, 1024, 38, 9, 1, false⟩, ⟨10691, 10755, 1024, 38, 9, 1, false⟩,
   ⟨10755, 10819, 1024, 38, 9, 1, false⟩, ⟨10819, 10883, 1024, 38, 9, 1, false⟩,
   ⟨10883, 10947, 1024, 38, 9, 1, false⟩, ⟨10947, 11011, 1024, 38, 9, 1, false⟩,
   ⟨11011, 11075, 1024, 38, 9, 1, false⟩, ⟨11075, 11139, 1024, 38, 9, 1, false⟩,
   ⟨11139, 11203, 1024, 38, 9, 1, false⟩, ⟨11203, 11267, 1024, 38, 9, 1, false⟩]
def pcp031_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11267, 11331, 1024, 37, 8, 1, false⟩, ⟨11331, 11395, 1024, 37, 8, 1, false⟩,
   ⟨11395, 11459, 1024, 37, 8, 1, false⟩, ⟨11459, 11523, 1024, 37, 8, 1, false⟩,
   ⟨11523, 11587, 1024, 37, 7, 1, false⟩, ⟨11587, 11715, 1024, 37, 9, 1, false⟩,
   ⟨11715, 11843, 1024, 37, 8, 1, false⟩, ⟨11843, 11971, 1024, 37, 8, 1, false⟩,
   ⟨11971, 12099, 1024, 37, 7, 1, false⟩, ⟨12099, 12227, 1024, 37, 7, 1, false⟩,
   ⟨12227, 12355, 1024, 37, 7, 1, false⟩, ⟨12355, 12483, 1024, 36, 7, 1, false⟩,
   ⟨12483, 12611, 1024, 36, 6, 1, false⟩, ⟨12611, 12867, 1024, 36, 9, 1, false⟩,
   ⟨12867, 13123, 1024, 36, 7, 1, false⟩, ⟨13123, 13379, 1024, 36, 7, 1, false⟩,
   ⟨13379, 13635, 1024, 35, 6, 1, false⟩, ⟨13635, 13891, 1024, 35, 6, 1, false⟩,
   ⟨13891, 14147, 1024, 35, 6, 1, false⟩, ⟨14147, 14403, 1024, 35, 6, 1, false⟩,
   ⟨14403, 14659, 1024, 34, 5, 1, false⟩, ⟨14659, 14915, 1024, 34, 5, 1, false⟩,
   ⟨14915, 15427, 1024, 34, 8, 1, false⟩, ⟨15427, 15939, 1024, 33, 7, 1, false⟩,
   ⟨15939, 16451, 1024, 33, 6, 1, false⟩, ⟨16451, 16963, 1024, 32, 6, 0, false⟩,
   ⟨16963, 17475, 1024, 32, 5, 0, false⟩, ⟨17475, 17987, 1024, 31, 5, 0, false⟩,
   ⟨17987, 18499, 1024, 31, 5, 0, false⟩, ⟨18499, 19011, 1024, 30, 5, 0, false⟩,
   ⟨19011, 19523, 1024, 30, 5, 0, false⟩, ⟨19523, 20035, 1024, 29, 4, 0, false⟩,
   ⟨20035, 21059, 1024, 29, 7, 1, false⟩, ⟨21059, 22083, 1024, 28, 6, 0, false⟩,
   ⟨22083, 23107, 1024, 27, 5, 0, false⟩, ⟨23107, 24131, 1024, 26, 5, 0, false⟩,
   ⟨24131, 25155, 1024, 25, 5, 0, false⟩, ⟨25155, 26179, 1024, 24, 5, 0, false⟩,
   ⟨26179, 27203, 1024, 23, 5, 0, false⟩, ⟨27203, 28227, 1024, 22, 4, 0, false⟩,
   ⟨28227, 29251, 1024, 21, 4, 0, false⟩, ⟨29251, 30275, 1024, 20, 4, 0, false⟩,
   ⟨30275, 32323, 1024, 19, 7, 0, false⟩, ⟨32323, 34371, 1024, 17, 6, 0, false⟩,
   ⟨34371, 36419, 1024, 15, 5, 0, false⟩, ⟨36419, 38467, 1024, 13, 5, 0, false⟩,
   ⟨38467, 40515, 1024, 11, 5, 0, false⟩, ⟨40515, 42563, 1024, 9, 5, 0, false⟩,
   ⟨42563, 44611, 1024, 7, 4, 0, false⟩, ⟨44611, 46659, 1024, 5, 4, 0, false⟩,
   ⟨46659, 49152, 1024, 3, 3, 0, false⟩]
def pcp031_od4_s1_boxes : List OddFastBox :=
  pcp031_od4_s1_boxes_c0 ++ pcp031_od4_s1_boxes_c1
private theorem pcp031_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 4 48 1 49152 1024
      11267 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 4 48 1 49152 1024
      6301 1024 (pcp031_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_59 <|
  hr
private theorem pcp031_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 4 48 1 49152 1024
      11267 1024 pcp031_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od4_s1_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp031_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 4 48 1 49152 1024
      6301 1024 pcp031_od4_s1_boxes = true :=
  pcp031_od4_s1_ok_s0 <|
  pcp031_od4_s1_ok_last

theorem pcp031_od4_s1 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 4
        6301 1024 49152 1024) :=
  pcp031_oddSeg 4 6301 1024 (by decide) 49152 1024 (by decide)
    pcp031_od4_s1_boxes rfl pcp031_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
