/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od4_s0_0 :
    pcp029_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_1 :
    pcp029_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_2 :
    pcp029_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_3 :
    pcp029_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_4 :
    pcp029_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_5 :
    pcp029_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_6 :
    pcp029_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_7 :
    pcp029_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_8 :
    pcp029_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_9 :
    pcp029_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_10 :
    pcp029_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_11 :
    pcp029_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_12 :
    pcp029_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_13 :
    pcp029_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_14 :
    pcp029_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_15 :
    pcp029_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_16 :
    pcp029_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_17 :
    pcp029_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_18 :
    pcp029_odBoxOk 4
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_19 :
    pcp029_odBoxOk 4
      ⟨380, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_20 :
    pcp029_odBoxOk 4
      ⟨381, 382, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_21 :
    pcp029_odBoxOk 4
      ⟨1528, 1529, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_22 :
    pcp029_odBoxOk 4
      ⟨3058, 3059, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s0_23 :
    pcp029_odBoxOk 4
      ⟨6118, 6119, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp029_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 9, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 11, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 13, 1, false⟩,
   ⟨184, 185, 32, 43, 10, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨378, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 380, 64, 43, 11, 1, false⟩, ⟨380, 381, 64, 43, 12, 1, false⟩,
   ⟨381, 382, 64, 43, 14, 1, false⟩, ⟨1528, 1529, 256, 49, 13, 1, false⟩,
   ⟨3058, 3059, 512, 49, 14, 1, false⟩, ⟨6118, 6119, 1024, 49, 15, 1, false⟩]
theorem pcp029_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 4 48 1 6119 1024 80 16 pcp029_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od4_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 4
        80 16 6119 1024) :=
  pcp029_oddSeg 4 80 16 (by decide) 6119 1024 (by decide)
    pcp029_od4_s0_boxes rfl pcp029_od4_s0_ok

theorem pcp029_od4_s1_0 :
    pcp029_odBoxOk 4
      ⟨6391, 6393, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_1 :
    pcp029_odBoxOk 4
      ⟨6393, 6397, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_2 :
    pcp029_odBoxOk 4
      ⟨6397, 6405, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_3 :
    pcp029_odBoxOk 4
      ⟨6405, 6421, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_4 :
    pcp029_odBoxOk 4
      ⟨6421, 6437, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_5 :
    pcp029_odBoxOk 4
      ⟨6437, 6469, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_6 :
    pcp029_odBoxOk 4
      ⟨6469, 6501, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_7 :
    pcp029_odBoxOk 4
      ⟨6501, 6533, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_8 :
    pcp029_odBoxOk 4
      ⟨6533, 6565, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_9 :
    pcp029_odBoxOk 4
      ⟨6565, 6597, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_10 :
    pcp029_odBoxOk 4
      ⟨6597, 6629, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_11 :
    pcp029_odBoxOk 4
      ⟨6629, 6693, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_12 :
    pcp029_odBoxOk 4
      ⟨6693, 6757, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_13 :
    pcp029_odBoxOk 4
      ⟨6757, 6821, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_14 :
    pcp029_odBoxOk 4
      ⟨6821, 6885, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_15 :
    pcp029_odBoxOk 4
      ⟨6885, 6949, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_16 :
    pcp029_odBoxOk 4
      ⟨6949, 7013, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_17 :
    pcp029_odBoxOk 4
      ⟨7013, 7077, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_18 :
    pcp029_odBoxOk 4
      ⟨7077, 7141, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_19 :
    pcp029_odBoxOk 4
      ⟨7141, 7205, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_20 :
    pcp029_odBoxOk 4
      ⟨7205, 7269, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_21 :
    pcp029_odBoxOk 4
      ⟨7269, 7333, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_22 :
    pcp029_odBoxOk 4
      ⟨7333, 7397, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_23 :
    pcp029_odBoxOk 4
      ⟨7397, 7461, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_24 :
    pcp029_odBoxOk 4
      ⟨7461, 7525, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_25 :
    pcp029_odBoxOk 4
      ⟨7525, 7589, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_26 :
    pcp029_odBoxOk 4
      ⟨7589, 7653, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_27 :
    pcp029_odBoxOk 4
      ⟨7653, 7717, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_28 :
    pcp029_odBoxOk 4
      ⟨7717, 7845, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_29 :
    pcp029_odBoxOk 4
      ⟨7845, 7973, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_30 :
    pcp029_odBoxOk 4
      ⟨7973, 8101, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_31 :
    pcp029_odBoxOk 4
      ⟨8101, 8229, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_32 :
    pcp029_odBoxOk 4
      ⟨8229, 8357, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_33 :
    pcp029_odBoxOk 4
      ⟨8357, 8485, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_34 :
    pcp029_odBoxOk 4
      ⟨8485, 8613, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_35 :
    pcp029_odBoxOk 4
      ⟨8613, 8741, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_36 :
    pcp029_odBoxOk 4
      ⟨8741, 8869, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_37 :
    pcp029_odBoxOk 4
      ⟨8869, 8997, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_38 :
    pcp029_odBoxOk 4
      ⟨8997, 9125, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_39 :
    pcp029_odBoxOk 4
      ⟨9125, 9253, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_40 :
    pcp029_odBoxOk 4
      ⟨9253, 9381, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_41 :
    pcp029_odBoxOk 4
      ⟨9381, 9509, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_42 :
    pcp029_odBoxOk 4
      ⟨9509, 9573, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_43 :
    pcp029_odBoxOk 4
      ⟨9573, 9637, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_44 :
    pcp029_odBoxOk 4
      ⟨9637, 9701, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_45 :
    pcp029_odBoxOk 4
      ⟨9701, 9765, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_46 :
    pcp029_odBoxOk 4
      ⟨9765, 9829, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_47 :
    pcp029_odBoxOk 4
      ⟨9829, 9893, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_48 :
    pcp029_odBoxOk 4
      ⟨9893, 9957, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_49 :
    pcp029_odBoxOk 4
      ⟨9957, 10021, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_50 :
    pcp029_odBoxOk 4
      ⟨10021, 10085, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_51 :
    pcp029_odBoxOk 4
      ⟨10085, 10149, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_52 :
    pcp029_odBoxOk 4
      ⟨10149, 10213, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_53 :
    pcp029_odBoxOk 4
      ⟨10213, 10277, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_54 :
    pcp029_odBoxOk 4
      ⟨10277, 10341, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_55 :
    pcp029_odBoxOk 4
      ⟨10341, 10405, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_56 :
    pcp029_odBoxOk 4
      ⟨10405, 10469, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_57 :
    pcp029_odBoxOk 4
      ⟨10469, 10533, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_58 :
    pcp029_odBoxOk 4
      ⟨10533, 10597, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_59 :
    pcp029_odBoxOk 4
      ⟨10597, 10661, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_60 :
    pcp029_odBoxOk 4
      ⟨10661, 10725, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_61 :
    pcp029_odBoxOk 4
      ⟨10725, 10789, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_62 :
    pcp029_odBoxOk 4
      ⟨10789, 10853, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_63 :
    pcp029_odBoxOk 4
      ⟨10853, 10917, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_64 :
    pcp029_odBoxOk 4
      ⟨10917, 10981, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_65 :
    pcp029_odBoxOk 4
      ⟨10981, 11109, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_66 :
    pcp029_odBoxOk 4
      ⟨11109, 11237, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_67 :
    pcp029_odBoxOk 4
      ⟨11237, 11365, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_68 :
    pcp029_odBoxOk 4
      ⟨11365, 11493, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_69 :
    pcp029_odBoxOk 4
      ⟨11493, 11621, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_70 :
    pcp029_odBoxOk 4
      ⟨11621, 11749, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_71 :
    pcp029_odBoxOk 4
      ⟨11749, 11877, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_72 :
    pcp029_odBoxOk 4
      ⟨11877, 12005, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_73 :
    pcp029_odBoxOk 4
      ⟨12005, 12133, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_74 :
    pcp029_odBoxOk 4
      ⟨12133, 12261, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_75 :
    pcp029_odBoxOk 4
      ⟨12261, 12389, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_76 :
    pcp029_odBoxOk 4
      ⟨12389, 12517, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_77 :
    pcp029_odBoxOk 4
      ⟨12517, 12645, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_78 :
    pcp029_odBoxOk 4
      ⟨12645, 12773, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_79 :
    pcp029_odBoxOk 4
      ⟨12773, 12901, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_80 :
    pcp029_odBoxOk 4
      ⟨12901, 13029, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_81 :
    pcp029_odBoxOk 4
      ⟨13029, 13157, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_82 :
    pcp029_odBoxOk 4
      ⟨13157, 13285, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_83 :
    pcp029_odBoxOk 4
      ⟨13285, 13413, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_84 :
    pcp029_odBoxOk 4
      ⟨13413, 13669, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_85 :
    pcp029_odBoxOk 4
      ⟨13669, 13925, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_86 :
    pcp029_odBoxOk 4
      ⟨13925, 14181, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_87 :
    pcp029_odBoxOk 4
      ⟨14181, 14437, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_88 :
    pcp029_odBoxOk 4
      ⟨14437, 14693, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_89 :
    pcp029_odBoxOk 4
      ⟨14693, 14949, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_90 :
    pcp029_odBoxOk 4
      ⟨14949, 15205, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_91 :
    pcp029_odBoxOk 4
      ⟨15205, 15461, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_92 :
    pcp029_odBoxOk 4
      ⟨15461, 15717, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_93 :
    pcp029_odBoxOk 4
      ⟨15717, 15973, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_94 :
    pcp029_odBoxOk 4
      ⟨15973, 16229, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_95 :
    pcp029_odBoxOk 4
      ⟨16229, 16485, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_96 :
    pcp029_odBoxOk 4
      ⟨16485, 16741, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_97 :
    pcp029_odBoxOk 4
      ⟨16741, 16997, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_98 :
    pcp029_odBoxOk 4
      ⟨16997, 17253, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_99 :
    pcp029_odBoxOk 4
      ⟨17253, 17509, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_100 :
    pcp029_odBoxOk 4
      ⟨17509, 17765, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_101 :
    pcp029_odBoxOk 4
      ⟨17765, 18277, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_102 :
    pcp029_odBoxOk 4
      ⟨18277, 18789, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_103 :
    pcp029_odBoxOk 4
      ⟨18789, 19301, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_104 :
    pcp029_odBoxOk 4
      ⟨19301, 19813, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_105 :
    pcp029_odBoxOk 4
      ⟨19813, 20325, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_106 :
    pcp029_odBoxOk 4
      ⟨20325, 20837, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_107 :
    pcp029_odBoxOk 4
      ⟨20837, 21349, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_108 :
    pcp029_odBoxOk 4
      ⟨21349, 21861, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_109 :
    pcp029_odBoxOk 4
      ⟨21861, 22373, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_110 :
    pcp029_odBoxOk 4
      ⟨22373, 22885, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_111 :
    pcp029_odBoxOk 4
      ⟨22885, 23397, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_112 :
    pcp029_odBoxOk 4
      ⟨23397, 23909, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_113 :
    pcp029_odBoxOk 4
      ⟨23909, 24421, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_114 :
    pcp029_odBoxOk 4
      ⟨24421, 24933, 1024, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_115 :
    pcp029_odBoxOk 4
      ⟨24933, 25445, 1024, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_116 :
    pcp029_odBoxOk 4
      ⟨25445, 25957, 1024, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_117 :
    pcp029_odBoxOk 4
      ⟨25957, 26469, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_118 :
    pcp029_odBoxOk 4
      ⟨26469, 26981, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_119 :
    pcp029_odBoxOk 4
      ⟨26981, 28005, 1024, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_120 :
    pcp029_odBoxOk 4
      ⟨28005, 29029, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_121 :
    pcp029_odBoxOk 4
      ⟨29029, 30053, 1024, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_122 :
    pcp029_odBoxOk 4
      ⟨30053, 31077, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_123 :
    pcp029_odBoxOk 4
      ⟨31077, 32101, 1024, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_124 :
    pcp029_odBoxOk 4
      ⟨32101, 33125, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_125 :
    pcp029_odBoxOk 4
      ⟨33125, 34149, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_126 :
    pcp029_odBoxOk 4
      ⟨34149, 35173, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_127 :
    pcp029_odBoxOk 4
      ⟨35173, 36197, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_128 :
    pcp029_odBoxOk 4
      ⟨36197, 37221, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_129 :
    pcp029_odBoxOk 4
      ⟨37221, 38245, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_130 :
    pcp029_odBoxOk 4
      ⟨38245, 39269, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_131 :
    pcp029_odBoxOk 4
      ⟨39269, 40293, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_132 :
    pcp029_odBoxOk 4
      ⟨40293, 41317, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_133 :
    pcp029_odBoxOk 4
      ⟨41317, 42341, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_134 :
    pcp029_odBoxOk 4
      ⟨42341, 43365, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_135 :
    pcp029_odBoxOk 4
      ⟨43365, 44389, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_136 :
    pcp029_odBoxOk 4
      ⟨44389, 45413, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_137 :
    pcp029_odBoxOk 4
      ⟨45413, 47461, 1024, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od4_s1_138 :
    pcp029_odBoxOk 4
      ⟨47461, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6391, 6393, 1024, 48, 13, 1, false⟩, ⟨6393, 6397, 1024, 48, 13, 1, false⟩,
   ⟨6397, 6405, 1024, 42, 12, 1, false⟩, ⟨6405, 6421, 1024, 42, 12, 1, false⟩,
   ⟨6421, 6437, 1024, 42, 11, 1, false⟩, ⟨6437, 6469, 1024, 42, 13, 1, false⟩,
   ⟨6469, 6501, 1024, 42, 11, 1, false⟩, ⟨6501, 6533, 1024, 42, 11, 1, false⟩,
   ⟨6533, 6565, 1024, 42, 10, 1, false⟩, ⟨6565, 6597, 1024, 42, 10, 1, false⟩,
   ⟨6597, 6629, 1024, 42, 9, 1, false⟩, ⟨6629, 6693, 1024, 42, 13, 1, false⟩,
   ⟨6693, 6757, 1024, 42, 11, 1, false⟩, ⟨6757, 6821, 1024, 42, 10, 1, false⟩,
   ⟨6821, 6885, 1024, 42, 9, 1, false⟩, ⟨6885, 6949, 1024, 42, 9, 1, false⟩,
   ⟨6949, 7013, 1024, 42, 9, 1, false⟩, ⟨7013, 7077, 1024, 42, 9, 1, false⟩,
   ⟨7077, 7141, 1024, 42, 9, 1, false⟩, ⟨7141, 7205, 1024, 42, 8, 1, false⟩,
   ⟨7205, 7269, 1024, 41, 8, 1, false⟩, ⟨7269, 7333, 1024, 41, 8, 1, false⟩,
   ⟨7333, 7397, 1024, 41, 8, 1, false⟩, ⟨7397, 7461, 1024, 41, 8, 1, false⟩,
   ⟨7461, 7525, 1024, 41, 7, 1, false⟩, ⟨7525, 7589, 1024, 41, 7, 1, false⟩,
   ⟨7589, 7653, 1024, 41, 7, 1, false⟩, ⟨7653, 7717, 1024, 41, 7, 1, false⟩,
   ⟨7717, 7845, 1024, 41, 11, 1, false⟩, ⟨7845, 7973, 1024, 41, 10, 1, false⟩,
   ⟨7973, 8101, 1024, 41, 9, 1, false⟩, ⟨8101, 8229, 1024, 41, 9, 1, false⟩,
   ⟨8229, 8357, 1024, 40, 9, 1, false⟩, ⟨8357, 8485, 1024, 40, 9, 1, false⟩,
   ⟨8485, 8613, 1024, 40, 9, 1, false⟩, ⟨8613, 8741, 1024, 40, 9, 1, false⟩,
   ⟨8741, 8869, 1024, 40, 9, 1, false⟩, ⟨8869, 8997, 1024, 40, 9, 1, false⟩,
   ⟨8997, 9125, 1024, 40, 9, 1, false⟩, ⟨9125, 9253, 1024, 40, 9, 1, false⟩,
   ⟨9253, 9381, 1024, 39, 10, 1, false⟩, ⟨9381, 9509, 1024, 39, 11, 1, false⟩,
   ⟨9509, 9573, 1024, 39, 7, 1, false⟩, ⟨9573, 9637, 1024, 39, 7, 1, false⟩,
   ⟨9637, 9701, 1024, 39, 7, 1, false⟩, ⟨9701, 9765, 1024, 39, 7, 1, false⟩,
   ⟨9765, 9829, 1024, 39, 7, 1, false⟩, ⟨9829, 9893, 1024, 39, 7, 1, false⟩,
   ⟨9893, 9957, 1024, 39, 7, 1, false⟩, ⟨9957, 10021, 1024, 39, 7, 1, false⟩,
   ⟨10021, 10085, 1024, 39, 7, 1, false⟩, ⟨10085, 10149, 1024, 39, 7, 1, false⟩,
   ⟨10149, 10213, 1024, 39, 7, 1, false⟩, ⟨10213, 10277, 1024, 39, 7, 1, false⟩,
   ⟨10277, 10341, 1024, 38, 7, 1, false⟩, ⟨10341, 10405, 1024, 38, 7, 1, false⟩,
   ⟨10405, 10469, 1024, 38, 7, 1, false⟩, ⟨10469, 10533, 1024, 38, 7, 1, false⟩,
   ⟨10533, 10597, 1024, 38, 7, 1, false⟩, ⟨10597, 10661, 1024, 38, 7, 1, false⟩]
def pcp029_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨10661, 10725, 1024, 38, 7, 1, false⟩, ⟨10725, 10789, 1024, 38, 7, 1, false⟩,
   ⟨10789, 10853, 1024, 38, 7, 1, false⟩, ⟨10853, 10917, 1024, 38, 7, 1, false⟩,
   ⟨10917, 10981, 1024, 38, 7, 1, false⟩, ⟨10981, 11109, 1024, 38, 11, 1, false⟩,
   ⟨11109, 11237, 1024, 38, 9, 1, false⟩, ⟨11237, 11365, 1024, 38, 8, 1, false⟩,
   ⟨11365, 11493, 1024, 37, 8, 1, false⟩, ⟨11493, 11621, 1024, 37, 7, 1, false⟩,
   ⟨11621, 11749, 1024, 37, 7, 1, false⟩, ⟨11749, 11877, 1024, 37, 7, 1, false⟩,
   ⟨11877, 12005, 1024, 37, 7, 1, false⟩, ⟨12005, 12133, 1024, 37, 7, 1, false⟩,
   ⟨12133, 12261, 1024, 37, 7, 1, false⟩, ⟨12261, 12389, 1024, 37, 7, 1, false⟩,
   ⟨12389, 12517, 1024, 36, 6, 1, false⟩, ⟨12517, 12645, 1024, 36, 6, 1, false⟩,
   ⟨12645, 12773, 1024, 36, 6, 1, false⟩, ⟨12773, 12901, 1024, 36, 6, 1, false⟩,
   ⟨12901, 13029, 1024, 36, 5, 1, false⟩, ⟨13029, 13157, 1024, 36, 5, 1, false⟩,
   ⟨13157, 13285, 1024, 36, 5, 1, false⟩, ⟨13285, 13413, 1024, 36, 5, 1, false⟩,
   ⟨13413, 13669, 1024, 35, 8, 1, false⟩, ⟨13669, 13925, 1024, 35, 7, 1, false⟩,
   ⟨13925, 14181, 1024, 35, 7, 1, false⟩, ⟨14181, 14437, 1024, 35, 6, 1, false⟩,
   ⟨14437, 14693, 1024, 34, 6, 1, false⟩, ⟨14693, 14949, 1024, 34, 6, 1, false⟩,
   ⟨14949, 15205, 1024, 34, 5, 1, false⟩, ⟨15205, 15461, 1024, 34, 5, 1, false⟩,
   ⟨15461, 15717, 1024, 33, 5, 1, false⟩, ⟨15717, 15973, 1024, 33, 5, 1, false⟩,
   ⟨15973, 16229, 1024, 33, 5, 1, false⟩, ⟨16229, 16485, 1024, 33, 5, 1, false⟩,
   ⟨16485, 16741, 1024, 32, 5, 1, false⟩, ⟨16741, 16997, 1024, 32, 5, 1, false⟩,
   ⟨16997, 17253, 1024, 32, 5, 1, false⟩, ⟨17253, 17509, 1024, 32, 5, 1, false⟩,
   ⟨17509, 17765, 1024, 31, 5, 1, false⟩, ⟨17765, 18277, 1024, 31, 7, 1, false⟩,
   ⟨18277, 18789, 1024, 31, 6, 1, false⟩, ⟨18789, 19301, 1024, 30, 6, 1, false⟩,
   ⟨19301, 19813, 1024, 30, 5, 1, false⟩, ⟨19813, 20325, 1024, 29, 5, 1, false⟩,
   ⟨20325, 20837, 1024, 29, 5, 1, false⟩, ⟨20837, 21349, 1024, 28, 5, 1, false⟩,
   ⟨21349, 21861, 1024, 28, 5, 1, false⟩, ⟨21861, 22373, 1024, 27, 5, 1, false⟩,
   ⟨22373, 22885, 1024, 27, 5, 1, false⟩, ⟨22885, 23397, 1024, 26, 5, 1, false⟩,
   ⟨23397, 23909, 1024, 26, 5, 1, false⟩, ⟨23909, 24421, 1024, 25, 5, 1, false⟩,
   ⟨24421, 24933, 1024, 25, 4, 1, false⟩, ⟨24933, 25445, 1024, 24, 4, 1, false⟩,
   ⟨25445, 25957, 1024, 24, 4, 1, false⟩, ⟨25957, 26469, 1024, 23, 6, 0, false⟩,
   ⟨26469, 26981, 1024, 23, 5, 0, false⟩, ⟨26981, 28005, 1024, 22, 7, 1, false⟩]
def pcp029_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨28005, 29029, 1024, 21, 6, 1, false⟩, ⟨29029, 30053, 1024, 20, 5, 1, false⟩,
   ⟨30053, 31077, 1024, 19, 5, 1, false⟩, ⟨31077, 32101, 1024, 18, 8, 0, false⟩,
   ⟨32101, 33125, 1024, 17, 6, 0, false⟩, ⟨33125, 34149, 1024, 16, 5, 0, false⟩,
   ⟨34149, 35173, 1024, 15, 5, 0, false⟩, ⟨35173, 36197, 1024, 14, 5, 0, false⟩,
   ⟨36197, 37221, 1024, 13, 5, 0, false⟩, ⟨37221, 38245, 1024, 12, 5, 0, false⟩,
   ⟨38245, 39269, 1024, 11, 5, 0, false⟩, ⟨39269, 40293, 1024, 10, 5, 0, false⟩,
   ⟨40293, 41317, 1024, 9, 4, 0, false⟩, ⟨41317, 42341, 1024, 8, 4, 0, false⟩,
   ⟨42341, 43365, 1024, 7, 4, 0, false⟩, ⟨43365, 44389, 1024, 6, 4, 0, false⟩,
   ⟨44389, 45413, 1024, 5, 4, 0, false⟩, ⟨45413, 47461, 1024, 4, 4, 1, false⟩,
   ⟨47461, 49152, 1024, 2, 2, 0, false⟩]
def pcp029_od4_s1_boxes : List OddFastBox :=
  pcp029_od4_s1_boxes_c0 ++ pcp029_od4_s1_boxes_c1 ++ pcp029_od4_s1_boxes_c2
private theorem pcp029_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 4 48 1 49152 1024
      10661 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 4 48 1 49152 1024
      6391 1024 (pcp029_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_59 <|
  hr
private theorem pcp029_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 4 48 1 49152 1024
      28005 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 4 48 1 49152 1024
      10661 1024 (pcp029_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_119 <|
  hr
private theorem pcp029_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 4 48 1 49152 1024
      28005 1024 pcp029_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od4_s1_138 <|
  checkOddSegFast_nil (by decide)
theorem pcp029_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 4 48 1 49152 1024
      6391 1024 pcp029_od4_s1_boxes = true :=
  pcp029_od4_s1_ok_s0 <|
  pcp029_od4_s1_ok_s1 <|
  pcp029_od4_s1_ok_last

theorem pcp029_od4_s1 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 4
        6391 1024 49152 1024) :=
  pcp029_oddSeg 4 6391 1024 (by decide) 49152 1024 (by decide)
    pcp029_od4_s1_boxes rfl pcp029_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
