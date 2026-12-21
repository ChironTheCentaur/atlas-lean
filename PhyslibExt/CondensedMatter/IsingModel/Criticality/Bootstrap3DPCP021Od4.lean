/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP021Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[1377/1000,2759/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp021_od4_s0_0 :
    pcp021_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_1 :
    pcp021_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_2 :
    pcp021_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_3 :
    pcp021_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_4 :
    pcp021_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_5 :
    pcp021_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_6 :
    pcp021_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_7 :
    pcp021_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_8 :
    pcp021_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_9 :
    pcp021_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_10 :
    pcp021_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_11 :
    pcp021_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_12 :
    pcp021_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_13 :
    pcp021_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_14 :
    pcp021_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_15 :
    pcp021_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_16 :
    pcp021_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_17 :
    pcp021_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_18 :
    pcp021_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_19 :
    pcp021_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_20 :
    pcp021_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_21 :
    pcp021_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_22 :
    pcp021_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_23 :
    pcp021_odBoxOk 4
      ⟨774, 775, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_24 :
    pcp021_odBoxOk 4
      ⟨775, 776, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_25 :
    pcp021_odBoxOk 4
      ⟨3104, 3105, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s0_26 :
    pcp021_odBoxOk 4
      ⟨6210, 6211, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
def pcp021_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 11, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 10, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨191, 192, 32, 43, 13, 1, false⟩,
   ⟨384, 385, 64, 42, 12, 1, false⟩, ⟨385, 386, 64, 42, 12, 1, false⟩,
   ⟨386, 387, 64, 42, 13, 1, false⟩, ⟨774, 775, 128, 42, 13, 1, false⟩,
   ⟨775, 776, 128, 42, 15, 1, false⟩, ⟨3104, 3105, 512, 48, 15, 1, false⟩,
   ⟨6210, 6211, 1024, 48, 15, 1, false⟩]
theorem pcp021_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 4 48 1 6211 1024 80 16 pcp021_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp021_od4_s0 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 4
        80 16 6211 1024) :=
  pcp021_oddSeg 4 80 16 (by decide) 6211 1024 (by decide)
    pcp021_od4_s0_boxes rfl pcp021_od4_s0_ok

theorem pcp021_od4_s1_0 :
    pcp021_odBoxOk 4
      ⟨6307, 6309, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_1 :
    pcp021_odBoxOk 4
      ⟨6309, 6313, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_2 :
    pcp021_odBoxOk 4
      ⟨6313, 6321, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_3 :
    pcp021_odBoxOk 4
      ⟨6321, 6337, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_4 :
    pcp021_odBoxOk 4
      ⟨6337, 6353, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_5 :
    pcp021_odBoxOk 4
      ⟨6353, 6369, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_6 :
    pcp021_odBoxOk 4
      ⟨6369, 6401, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_7 :
    pcp021_odBoxOk 4
      ⟨6401, 6433, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_8 :
    pcp021_odBoxOk 4
      ⟨6433, 6465, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_9 :
    pcp021_odBoxOk 4
      ⟨6465, 6497, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_10 :
    pcp021_odBoxOk 4
      ⟨6497, 6529, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_11 :
    pcp021_odBoxOk 4
      ⟨6529, 6561, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_12 :
    pcp021_odBoxOk 4
      ⟨6561, 6625, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_13 :
    pcp021_odBoxOk 4
      ⟨6625, 6689, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_14 :
    pcp021_odBoxOk 4
      ⟨6689, 6753, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_15 :
    pcp021_odBoxOk 4
      ⟨6753, 6817, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_16 :
    pcp021_odBoxOk 4
      ⟨6817, 6881, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_17 :
    pcp021_odBoxOk 4
      ⟨6881, 6945, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_18 :
    pcp021_odBoxOk 4
      ⟨6945, 7009, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_19 :
    pcp021_odBoxOk 4
      ⟨7009, 7073, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_20 :
    pcp021_odBoxOk 4
      ⟨7073, 7137, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_21 :
    pcp021_odBoxOk 4
      ⟨7137, 7201, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_22 :
    pcp021_odBoxOk 4
      ⟨7201, 7265, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_23 :
    pcp021_odBoxOk 4
      ⟨7265, 7393, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_24 :
    pcp021_odBoxOk 4
      ⟨7393, 7521, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_25 :
    pcp021_odBoxOk 4
      ⟨7521, 7649, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_26 :
    pcp021_odBoxOk 4
      ⟨7649, 7777, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_27 :
    pcp021_odBoxOk 4
      ⟨7777, 7905, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_28 :
    pcp021_odBoxOk 4
      ⟨7905, 8033, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_29 :
    pcp021_odBoxOk 4
      ⟨8033, 8161, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_30 :
    pcp021_odBoxOk 4
      ⟨8161, 8289, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_31 :
    pcp021_odBoxOk 4
      ⟨8289, 8417, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_32 :
    pcp021_odBoxOk 4
      ⟨8417, 8545, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_33 :
    pcp021_odBoxOk 4
      ⟨8545, 8673, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_34 :
    pcp021_odBoxOk 4
      ⟨8673, 8801, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_35 :
    pcp021_odBoxOk 4
      ⟨8801, 8929, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_36 :
    pcp021_odBoxOk 4
      ⟨8929, 9057, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_37 :
    pcp021_odBoxOk 4
      ⟨9057, 9185, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_38 :
    pcp021_odBoxOk 4
      ⟨9185, 9313, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_39 :
    pcp021_odBoxOk 4
      ⟨9313, 9441, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_40 :
    pcp021_odBoxOk 4
      ⟨9441, 9569, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_41 :
    pcp021_odBoxOk 4
      ⟨9569, 9697, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_42 :
    pcp021_odBoxOk 4
      ⟨9697, 9825, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_43 :
    pcp021_odBoxOk 4
      ⟨9825, 9953, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_44 :
    pcp021_odBoxOk 4
      ⟨9953, 10017, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_45 :
    pcp021_odBoxOk 4
      ⟨10017, 10081, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_46 :
    pcp021_odBoxOk 4
      ⟨10081, 10145, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_47 :
    pcp021_odBoxOk 4
      ⟨10145, 10209, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_48 :
    pcp021_odBoxOk 4
      ⟨10209, 10273, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_49 :
    pcp021_odBoxOk 4
      ⟨10273, 10337, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_50 :
    pcp021_odBoxOk 4
      ⟨10337, 10401, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_51 :
    pcp021_odBoxOk 4
      ⟨10401, 10465, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_52 :
    pcp021_odBoxOk 4
      ⟨10465, 10529, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_53 :
    pcp021_odBoxOk 4
      ⟨10529, 10593, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_54 :
    pcp021_odBoxOk 4
      ⟨10593, 10657, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_55 :
    pcp021_odBoxOk 4
      ⟨10657, 10721, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_56 :
    pcp021_odBoxOk 4
      ⟨10721, 10785, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_57 :
    pcp021_odBoxOk 4
      ⟨10785, 10849, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_58 :
    pcp021_odBoxOk 4
      ⟨10849, 10913, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_59 :
    pcp021_odBoxOk 4
      ⟨10913, 10977, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_60 :
    pcp021_odBoxOk 4
      ⟨10977, 11041, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_61 :
    pcp021_odBoxOk 4
      ⟨11041, 11105, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_62 :
    pcp021_odBoxOk 4
      ⟨11105, 11169, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_63 :
    pcp021_odBoxOk 4
      ⟨11169, 11233, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_64 :
    pcp021_odBoxOk 4
      ⟨11233, 11297, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_65 :
    pcp021_odBoxOk 4
      ⟨11297, 11361, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_66 :
    pcp021_odBoxOk 4
      ⟨11361, 11489, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_67 :
    pcp021_odBoxOk 4
      ⟨11489, 11617, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_68 :
    pcp021_odBoxOk 4
      ⟨11617, 11745, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_69 :
    pcp021_odBoxOk 4
      ⟨11745, 11873, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_70 :
    pcp021_odBoxOk 4
      ⟨11873, 12001, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_71 :
    pcp021_odBoxOk 4
      ⟨12001, 12129, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_72 :
    pcp021_odBoxOk 4
      ⟨12129, 12257, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_73 :
    pcp021_odBoxOk 4
      ⟨12257, 12385, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_74 :
    pcp021_odBoxOk 4
      ⟨12385, 12513, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_75 :
    pcp021_odBoxOk 4
      ⟨12513, 12641, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_76 :
    pcp021_odBoxOk 4
      ⟨12641, 12769, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_77 :
    pcp021_odBoxOk 4
      ⟨12769, 12897, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_78 :
    pcp021_odBoxOk 4
      ⟨12897, 13025, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_79 :
    pcp021_odBoxOk 4
      ⟨13025, 13281, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_80 :
    pcp021_odBoxOk 4
      ⟨13281, 13537, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_81 :
    pcp021_odBoxOk 4
      ⟨13537, 13793, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_82 :
    pcp021_odBoxOk 4
      ⟨13793, 14049, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_83 :
    pcp021_odBoxOk 4
      ⟨14049, 14305, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_84 :
    pcp021_odBoxOk 4
      ⟨14305, 14561, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_85 :
    pcp021_odBoxOk 4
      ⟨14561, 14817, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_86 :
    pcp021_odBoxOk 4
      ⟨14817, 15073, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_87 :
    pcp021_odBoxOk 4
      ⟨15073, 15329, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_88 :
    pcp021_odBoxOk 4
      ⟨15329, 15585, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_89 :
    pcp021_odBoxOk 4
      ⟨15585, 15841, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_90 :
    pcp021_odBoxOk 4
      ⟨15841, 16097, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_91 :
    pcp021_odBoxOk 4
      ⟨16097, 16609, 1024, 33, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_92 :
    pcp021_odBoxOk 4
      ⟨16609, 17121, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_93 :
    pcp021_odBoxOk 4
      ⟨17121, 17633, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_94 :
    pcp021_odBoxOk 4
      ⟨17633, 18145, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_95 :
    pcp021_odBoxOk 4
      ⟨18145, 18657, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_96 :
    pcp021_odBoxOk 4
      ⟨18657, 19169, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_97 :
    pcp021_odBoxOk 4
      ⟨19169, 19681, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_98 :
    pcp021_odBoxOk 4
      ⟨19681, 20193, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_99 :
    pcp021_odBoxOk 4
      ⟨20193, 20705, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_100 :
    pcp021_odBoxOk 4
      ⟨20705, 21217, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_101 :
    pcp021_odBoxOk 4
      ⟨21217, 21729, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_102 :
    pcp021_odBoxOk 4
      ⟨21729, 22241, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_103 :
    pcp021_odBoxOk 4
      ⟨22241, 22753, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_104 :
    pcp021_odBoxOk 4
      ⟨22753, 23265, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_105 :
    pcp021_odBoxOk 4
      ⟨23265, 24289, 1024, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_106 :
    pcp021_odBoxOk 4
      ⟨24289, 25313, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_107 :
    pcp021_odBoxOk 4
      ⟨25313, 26337, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_108 :
    pcp021_odBoxOk 4
      ⟨26337, 27361, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_109 :
    pcp021_odBoxOk 4
      ⟨27361, 28385, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_110 :
    pcp021_odBoxOk 4
      ⟨28385, 29409, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_111 :
    pcp021_odBoxOk 4
      ⟨29409, 30433, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_112 :
    pcp021_odBoxOk 4
      ⟨30433, 31457, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_113 :
    pcp021_odBoxOk 4
      ⟨31457, 32481, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_114 :
    pcp021_odBoxOk 4
      ⟨32481, 33505, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_115 :
    pcp021_odBoxOk 4
      ⟨33505, 34529, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_116 :
    pcp021_odBoxOk 4
      ⟨34529, 35553, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_117 :
    pcp021_odBoxOk 4
      ⟨35553, 36577, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_118 :
    pcp021_odBoxOk 4
      ⟨36577, 37601, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_119 :
    pcp021_odBoxOk 4
      ⟨37601, 39649, 1024, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_120 :
    pcp021_odBoxOk 4
      ⟨39649, 41697, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_121 :
    pcp021_odBoxOk 4
      ⟨41697, 43745, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_122 :
    pcp021_odBoxOk 4
      ⟨43745, 45793, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_123 :
    pcp021_odBoxOk 4
      ⟨91586, 94945, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp021_od4_s1_124 :
    pcp021_odBoxOk 4
      ⟨94945, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp021_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6307, 6309, 1024, 48, 16, 1, false⟩, ⟨6309, 6313, 1024, 48, 14, 1, false⟩,
   ⟨6313, 6321, 1024, 42, 14, 1, false⟩, ⟨6321, 6337, 1024, 42, 14, 1, false⟩,
   ⟨6337, 6353, 1024, 42, 13, 1, false⟩, ⟨6353, 6369, 1024, 42, 12, 1, false⟩,
   ⟨6369, 6401, 1024, 42, 14, 1, false⟩, ⟨6401, 6433, 1024, 42, 12, 1, false⟩,
   ⟨6433, 6465, 1024, 42, 11, 1, false⟩, ⟨6465, 6497, 1024, 42, 11, 1, false⟩,
   ⟨6497, 6529, 1024, 42, 10, 1, false⟩, ⟨6529, 6561, 1024, 42, 10, 1, false⟩,
   ⟨6561, 6625, 1024, 42, 12, 1, false⟩, ⟨6625, 6689, 1024, 42, 11, 1, false⟩,
   ⟨6689, 6753, 1024, 42, 10, 1, false⟩, ⟨6753, 6817, 1024, 42, 9, 1, false⟩,
   ⟨6817, 6881, 1024, 42, 9, 1, false⟩, ⟨6881, 6945, 1024, 42, 9, 1, false⟩,
   ⟨6945, 7009, 1024, 42, 9, 1, false⟩, ⟨7009, 7073, 1024, 42, 8, 1, false⟩,
   ⟨7073, 7137, 1024, 42, 8, 1, false⟩, ⟨7137, 7201, 1024, 42, 8, 1, false⟩,
   ⟨7201, 7265, 1024, 41, 8, 1, false⟩, ⟨7265, 7393, 1024, 41, 10, 1, false⟩,
   ⟨7393, 7521, 1024, 41, 9, 1, false⟩, ⟨7521, 7649, 1024, 41, 9, 1, false⟩,
   ⟨7649, 7777, 1024, 41, 9, 1, false⟩, ⟨7777, 7905, 1024, 41, 9, 1, false⟩,
   ⟨7905, 8033, 1024, 41, 8, 1, false⟩, ⟨8033, 8161, 1024, 41, 8, 1, false⟩,
   ⟨8161, 8289, 1024, 41, 8, 1, false⟩, ⟨8289, 8417, 1024, 40, 8, 1, false⟩,
   ⟨8417, 8545, 1024, 40, 8, 1, false⟩, ⟨8545, 8673, 1024, 40, 8, 1, false⟩,
   ⟨8673, 8801, 1024, 40, 8, 1, false⟩, ⟨8801, 8929, 1024, 40, 8, 1, false⟩,
   ⟨8929, 9057, 1024, 40, 8, 1, false⟩, ⟨9057, 9185, 1024, 40, 8, 1, false⟩,
   ⟨9185, 9313, 1024, 40, 8, 1, false⟩, ⟨9313, 9441, 1024, 39, 8, 1, false⟩,
   ⟨9441, 9569, 1024, 39, 9, 1, false⟩, ⟨9569, 9697, 1024, 39, 9, 1, false⟩,
   ⟨9697, 9825, 1024, 39, 9, 1, false⟩, ⟨9825, 9953, 1024, 39, 10, 1, false⟩,
   ⟨9953, 10017, 1024, 39, 7, 1, false⟩, ⟨10017, 10081, 1024, 39, 7, 1, false⟩,
   ⟨10081, 10145, 1024, 39, 7, 1, false⟩, ⟨10145, 10209, 1024, 39, 7, 1, false⟩,
   ⟨10209, 10273, 1024, 39, 7, 1, false⟩, ⟨10273, 10337, 1024, 38, 8, 1, false⟩,
   ⟨10337, 10401, 1024, 38, 8, 1, false⟩, ⟨10401, 10465, 1024, 38, 8, 1, false⟩,
   ⟨10465, 10529, 1024, 38, 8, 1, false⟩, ⟨10529, 10593, 1024, 38, 8, 1, false⟩,
   ⟨10593, 10657, 1024, 38, 8, 1, false⟩, ⟨10657, 10721, 1024, 38, 8, 1, false⟩,
   ⟨10721, 10785, 1024, 38, 8, 1, false⟩, ⟨10785, 10849, 1024, 38, 8, 1, false⟩,
   ⟨10849, 10913, 1024, 38, 8, 1, false⟩, ⟨10913, 10977, 1024, 38, 8, 1, false⟩]
def pcp021_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨10977, 11041, 1024, 38, 8, 1, false⟩, ⟨11041, 11105, 1024, 38, 7, 1, false⟩,
   ⟨11105, 11169, 1024, 38, 7, 1, false⟩, ⟨11169, 11233, 1024, 38, 7, 1, false⟩,
   ⟨11233, 11297, 1024, 38, 7, 1, false⟩, ⟨11297, 11361, 1024, 37, 7, 1, false⟩,
   ⟨11361, 11489, 1024, 37, 10, 1, false⟩, ⟨11489, 11617, 1024, 37, 9, 1, false⟩,
   ⟨11617, 11745, 1024, 37, 8, 1, false⟩, ⟨11745, 11873, 1024, 37, 8, 1, false⟩,
   ⟨11873, 12001, 1024, 37, 7, 1, false⟩, ⟨12001, 12129, 1024, 37, 7, 1, false⟩,
   ⟨12129, 12257, 1024, 37, 7, 1, false⟩, ⟨12257, 12385, 1024, 37, 7, 1, false⟩,
   ⟨12385, 12513, 1024, 36, 7, 1, false⟩, ⟨12513, 12641, 1024, 36, 6, 1, false⟩,
   ⟨12641, 12769, 1024, 36, 6, 1, false⟩, ⟨12769, 12897, 1024, 36, 6, 1, false⟩,
   ⟨12897, 13025, 1024, 36, 6, 1, false⟩, ⟨13025, 13281, 1024, 36, 8, 1, false⟩,
   ⟨13281, 13537, 1024, 36, 7, 1, false⟩, ⟨13537, 13793, 1024, 35, 7, 1, false⟩,
   ⟨13793, 14049, 1024, 35, 6, 1, false⟩, ⟨14049, 14305, 1024, 35, 6, 1, false⟩,
   ⟨14305, 14561, 1024, 35, 6, 1, false⟩, ⟨14561, 14817, 1024, 34, 6, 1, false⟩,
   ⟨14817, 15073, 1024, 34, 5, 1, false⟩, ⟨15073, 15329, 1024, 34, 5, 1, false⟩,
   ⟨15329, 15585, 1024, 34, 5, 1, false⟩, ⟨15585, 15841, 1024, 33, 5, 1, false⟩,
   ⟨15841, 16097, 1024, 33, 5, 1, false⟩, ⟨16097, 16609, 1024, 33, 9, 1, false⟩,
   ⟨16609, 17121, 1024, 32, 7, 1, false⟩, ⟨17121, 17633, 1024, 32, 6, 1, false⟩,
   ⟨17633, 18145, 1024, 31, 6, 1, false⟩, ⟨18145, 18657, 1024, 31, 5, 1, false⟩,
   ⟨18657, 19169, 1024, 30, 5, 1, false⟩, ⟨19169, 19681, 1024, 30, 5, 1, false⟩,
   ⟨19681, 20193, 1024, 29, 5, 1, false⟩, ⟨20193, 20705, 1024, 29, 5, 1, false⟩,
   ⟨20705, 21217, 1024, 28, 6, 0, false⟩, ⟨21217, 21729, 1024, 28, 6, 0, false⟩,
   ⟨21729, 22241, 1024, 27, 5, 0, false⟩, ⟨22241, 22753, 1024, 27, 5, 0, false⟩,
   ⟨22753, 23265, 1024, 26, 5, 0, false⟩, ⟨23265, 24289, 1024, 26, 7, 1, false⟩,
   ⟨24289, 25313, 1024, 25, 6, 1, false⟩, ⟨25313, 26337, 1024, 24, 7, 0, false⟩,
   ⟨26337, 27361, 1024, 23, 6, 0, false⟩, ⟨27361, 28385, 1024, 22, 5, 0, false⟩,
   ⟨28385, 29409, 1024, 21, 5, 0, false⟩, ⟨29409, 30433, 1024, 20, 5, 0, false⟩,
   ⟨30433, 31457, 1024, 19, 5, 0, false⟩, ⟨31457, 32481, 1024, 18, 5, 0, false⟩,
   ⟨32481, 33505, 1024, 17, 5, 0, false⟩, ⟨33505, 34529, 1024, 16, 4, 0, false⟩,
   ⟨34529, 35553, 1024, 15, 4, 0, false⟩, ⟨35553, 36577, 1024, 14, 4, 0, false⟩,
   ⟨36577, 37601, 1024, 13, 4, 0, false⟩, ⟨37601, 39649, 1024, 12, 7, 1, false⟩]
def pcp021_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨39649, 41697, 1024, 10, 6, 0, false⟩, ⟨41697, 43745, 1024, 8, 6, 0, false⟩,
   ⟨43745, 45793, 1024, 6, 5, 0, false⟩, ⟨91586, 94945, 2048, 4, 4, 0, false⟩,
   ⟨94945, 98304, 2048, 2, 2, 0, false⟩]
def pcp021_od4_s1_boxes : List OddFastBox :=
  pcp021_od4_s1_boxes_c0 ++ pcp021_od4_s1_boxes_c1 ++ pcp021_od4_s1_boxes_c2
private theorem pcp021_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 4 48 1 98304 2048
      10977 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 4 48 1 98304 2048
      6307 1024 (pcp021_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_59 <|
  hr
private theorem pcp021_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 4 48 1 98304 2048
      39649 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 4 48 1 98304 2048
      10977 1024 (pcp021_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_119 <|
  hr
private theorem pcp021_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 4 48 1 98304 2048
      39649 1024 pcp021_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp021_od4_s1_124 <|
  checkOddSegFast_nil (by decide)
theorem pcp021_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp021_pPos pcp021_pNeg pcp021_pPosCol pcp021_pNegCol
      1030 1034 2754 2759 2000 4 48 1 98304 2048
      6307 1024 pcp021_od4_s1_boxes = true :=
  pcp021_od4_s1_ok_s0 <|
  pcp021_od4_s1_ok_s1 <|
  pcp021_od4_s1_ok_last

theorem pcp021_od4_s1 :
    OnRect 1030 1034 2754 2759 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp021_alpha 48 1 4
        6307 1024 98304 2048) :=
  pcp021_oddSeg 4 6307 1024 (by decide) 98304 2048 (by decide)
    pcp021_od4_s1_boxes rfl pcp021_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
