/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP040Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[101/80,509/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp040_od4_s0_0 :
    pcp040_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_1 :
    pcp040_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_2 :
    pcp040_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_3 :
    pcp040_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_4 :
    pcp040_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_5 :
    pcp040_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_6 :
    pcp040_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_7 :
    pcp040_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_8 :
    pcp040_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_9 :
    pcp040_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_10 :
    pcp040_odBoxOk 4
      ⟨90, 91, 16, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_11 :
    pcp040_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_12 :
    pcp040_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_13 :
    pcp040_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_14 :
    pcp040_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_15 :
    pcp040_odBoxOk 4
      ⟨186, 187, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_16 :
    pcp040_odBoxOk 4
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_17 :
    pcp040_odBoxOk 4
      ⟨375, 376, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_18 :
    pcp040_odBoxOk 4
      ⟨376, 377, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_19 :
    pcp040_odBoxOk 4
      ⟨754, 755, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_20 :
    pcp040_odBoxOk 4
      ⟨755, 756, 128, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_21 :
    pcp040_odBoxOk 4
      ⟨3024, 3025, 512, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s0_22 :
    pcp040_odBoxOk 4
      ⟨6050, 6051, 1024, 49, 16, 2, false⟩ = true := by
  decide +kernel
def pcp040_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 12, 1, false⟩, ⟨90, 91, 16, 43, 14, 1, false⟩,
   ⟨182, 183, 32, 43, 11, 1, false⟩, ⟨183, 184, 32, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 11, 1, false⟩, ⟨185, 186, 32, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 13, 1, false⟩, ⟨374, 375, 64, 43, 12, 1, false⟩,
   ⟨375, 376, 64, 43, 13, 1, false⟩, ⟨376, 377, 64, 43, 13, 1, false⟩,
   ⟨754, 755, 128, 43, 13, 1, false⟩, ⟨755, 756, 128, 43, 15, 2, false⟩,
   ⟨3024, 3025, 512, 49, 15, 2, false⟩, ⟨6050, 6051, 1024, 49, 16, 2, false⟩]
theorem pcp040_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 4 48 1 6051 1024 80 16 pcp040_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od4_s0 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 4
        80 16 6051 1024) :=
  pcp040_oddSeg 4 80 16 (by decide) 6051 1024 (by decide)
    pcp040_od4_s0_boxes rfl pcp040_od4_s0_ok

theorem pcp040_od4_s1_0 :
    pcp040_odBoxOk 4
      ⟨6163, 6165, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_1 :
    pcp040_odBoxOk 4
      ⟨6165, 6169, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_2 :
    pcp040_odBoxOk 4
      ⟨6169, 6177, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_3 :
    pcp040_odBoxOk 4
      ⟨6177, 6193, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_4 :
    pcp040_odBoxOk 4
      ⟨6193, 6225, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_5 :
    pcp040_odBoxOk 4
      ⟨6225, 6257, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_6 :
    pcp040_odBoxOk 4
      ⟨6257, 6289, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_7 :
    pcp040_odBoxOk 4
      ⟨6289, 6321, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_8 :
    pcp040_odBoxOk 4
      ⟨6321, 6385, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_9 :
    pcp040_odBoxOk 4
      ⟨6385, 6449, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_10 :
    pcp040_odBoxOk 4
      ⟨6449, 6513, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_11 :
    pcp040_odBoxOk 4
      ⟨6513, 6577, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_12 :
    pcp040_odBoxOk 4
      ⟨6577, 6641, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_13 :
    pcp040_odBoxOk 4
      ⟨6641, 6705, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_14 :
    pcp040_odBoxOk 4
      ⟨6705, 6833, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_15 :
    pcp040_odBoxOk 4
      ⟨6833, 6961, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_16 :
    pcp040_odBoxOk 4
      ⟨6961, 7089, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_17 :
    pcp040_odBoxOk 4
      ⟨7089, 7217, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_18 :
    pcp040_odBoxOk 4
      ⟨7217, 7345, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_19 :
    pcp040_odBoxOk 4
      ⟨7345, 7473, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_20 :
    pcp040_odBoxOk 4
      ⟨7473, 7601, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_21 :
    pcp040_odBoxOk 4
      ⟨7601, 7729, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_22 :
    pcp040_odBoxOk 4
      ⟨7729, 7857, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_23 :
    pcp040_odBoxOk 4
      ⟨7857, 8113, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_24 :
    pcp040_odBoxOk 4
      ⟨8113, 8369, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_25 :
    pcp040_odBoxOk 4
      ⟨8369, 8625, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_26 :
    pcp040_odBoxOk 4
      ⟨8625, 8881, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_27 :
    pcp040_odBoxOk 4
      ⟨8881, 9137, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_28 :
    pcp040_odBoxOk 4
      ⟨9137, 9393, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_29 :
    pcp040_odBoxOk 4
      ⟨9393, 9649, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_30 :
    pcp040_odBoxOk 4
      ⟨9649, 9905, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_31 :
    pcp040_odBoxOk 4
      ⟨9905, 10161, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_32 :
    pcp040_odBoxOk 4
      ⟨10161, 10417, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_33 :
    pcp040_odBoxOk 4
      ⟨10417, 10673, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_34 :
    pcp040_odBoxOk 4
      ⟨10673, 10929, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_35 :
    pcp040_odBoxOk 4
      ⟨10929, 11185, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_36 :
    pcp040_odBoxOk 4
      ⟨11185, 11441, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_37 :
    pcp040_odBoxOk 4
      ⟨11441, 11953, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_38 :
    pcp040_odBoxOk 4
      ⟨11953, 12465, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_39 :
    pcp040_odBoxOk 4
      ⟨12465, 12977, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_40 :
    pcp040_odBoxOk 4
      ⟨12977, 13489, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_41 :
    pcp040_odBoxOk 4
      ⟨13489, 14001, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_42 :
    pcp040_odBoxOk 4
      ⟨14001, 14513, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_43 :
    pcp040_odBoxOk 4
      ⟨14513, 15025, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_44 :
    pcp040_odBoxOk 4
      ⟨15025, 15537, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_45 :
    pcp040_odBoxOk 4
      ⟨15537, 16049, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_46 :
    pcp040_odBoxOk 4
      ⟨16049, 16561, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_47 :
    pcp040_odBoxOk 4
      ⟨16561, 17073, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_48 :
    pcp040_odBoxOk 4
      ⟨17073, 17585, 1024, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_49 :
    pcp040_odBoxOk 4
      ⟨17585, 18609, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_50 :
    pcp040_odBoxOk 4
      ⟨18609, 19633, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_51 :
    pcp040_odBoxOk 4
      ⟨19633, 20657, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_52 :
    pcp040_odBoxOk 4
      ⟨20657, 21681, 1024, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_53 :
    pcp040_odBoxOk 4
      ⟨21681, 22705, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_54 :
    pcp040_odBoxOk 4
      ⟨22705, 23729, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_55 :
    pcp040_odBoxOk 4
      ⟨23729, 24753, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_56 :
    pcp040_odBoxOk 4
      ⟨24753, 25777, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_57 :
    pcp040_odBoxOk 4
      ⟨25777, 26801, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_58 :
    pcp040_odBoxOk 4
      ⟨26801, 27825, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_59 :
    pcp040_odBoxOk 4
      ⟨27825, 28849, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_60 :
    pcp040_odBoxOk 4
      ⟨28849, 30897, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_61 :
    pcp040_odBoxOk 4
      ⟨30897, 32945, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_62 :
    pcp040_odBoxOk 4
      ⟨32945, 34993, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_63 :
    pcp040_odBoxOk 4
      ⟨34993, 37041, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_64 :
    pcp040_odBoxOk 4
      ⟨37041, 39089, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_65 :
    pcp040_odBoxOk 4
      ⟨39089, 41137, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_66 :
    pcp040_odBoxOk 4
      ⟨41137, 43185, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_67 :
    pcp040_odBoxOk 4
      ⟨43185, 45233, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_68 :
    pcp040_odBoxOk 4
      ⟨90466, 94385, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od4_s1_69 :
    pcp040_odBoxOk 4
      ⟨94385, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp040_od4_s1_boxes : List OddFastBox :=
  [⟨6163, 6165, 1024, 48, 13, 1, false⟩, ⟨6165, 6169, 1024, 48, 13, 1, false⟩,
   ⟨6169, 6177, 1024, 42, 13, 1, false⟩, ⟨6177, 6193, 1024, 42, 13, 1, false⟩,
   ⟨6193, 6225, 1024, 42, 14, 1, false⟩, ⟨6225, 6257, 1024, 42, 12, 1, false⟩,
   ⟨6257, 6289, 1024, 42, 11, 1, false⟩, ⟨6289, 6321, 1024, 42, 11, 1, false⟩,
   ⟨6321, 6385, 1024, 42, 12, 1, false⟩, ⟨6385, 6449, 1024, 42, 11, 1, false⟩,
   ⟨6449, 6513, 1024, 42, 10, 1, false⟩, ⟨6513, 6577, 1024, 42, 9, 1, false⟩,
   ⟨6577, 6641, 1024, 42, 9, 1, false⟩, ⟨6641, 6705, 1024, 42, 9, 1, false⟩,
   ⟨6705, 6833, 1024, 42, 10, 1, false⟩, ⟨6833, 6961, 1024, 42, 9, 1, false⟩,
   ⟨6961, 7089, 1024, 42, 9, 1, false⟩, ⟨7089, 7217, 1024, 42, 8, 1, false⟩,
   ⟨7217, 7345, 1024, 41, 8, 1, false⟩, ⟨7345, 7473, 1024, 41, 7, 1, false⟩,
   ⟨7473, 7601, 1024, 41, 7, 1, false⟩, ⟨7601, 7729, 1024, 41, 7, 1, false⟩,
   ⟨7729, 7857, 1024, 41, 7, 1, false⟩, ⟨7857, 8113, 1024, 41, 9, 1, false⟩,
   ⟨8113, 8369, 1024, 41, 8, 1, false⟩, ⟨8369, 8625, 1024, 40, 7, 1, false⟩,
   ⟨8625, 8881, 1024, 40, 7, 1, false⟩, ⟨8881, 9137, 1024, 40, 7, 1, false⟩,
   ⟨9137, 9393, 1024, 40, 7, 1, false⟩, ⟨9393, 9649, 1024, 39, 6, 1, false⟩,
   ⟨9649, 9905, 1024, 39, 6, 1, false⟩, ⟨9905, 10161, 1024, 39, 6, 1, false⟩,
   ⟨10161, 10417, 1024, 39, 6, 1, false⟩, ⟨10417, 10673, 1024, 38, 5, 1, false⟩,
   ⟨10673, 10929, 1024, 38, 5, 1, false⟩, ⟨10929, 11185, 1024, 38, 5, 1, false⟩,
   ⟨11185, 11441, 1024, 38, 5, 1, false⟩, ⟨11441, 11953, 1024, 37, 8, 1, false⟩,
   ⟨11953, 12465, 1024, 37, 7, 1, false⟩, ⟨12465, 12977, 1024, 36, 6, 1, false⟩,
   ⟨12977, 13489, 1024, 36, 6, 1, false⟩, ⟨13489, 14001, 1024, 35, 5, 1, false⟩,
   ⟨14001, 14513, 1024, 35, 5, 1, false⟩, ⟨14513, 15025, 1024, 34, 5, 1, false⟩,
   ⟨15025, 15537, 1024, 34, 5, 1, false⟩, ⟨15537, 16049, 1024, 33, 5, 1, false⟩,
   ⟨16049, 16561, 1024, 33, 5, 1, false⟩, ⟨16561, 17073, 1024, 32, 5, 1, false⟩,
   ⟨17073, 17585, 1024, 32, 4, 1, false⟩, ⟨17585, 18609, 1024, 31, 7, 1, false⟩,
   ⟨18609, 19633, 1024, 30, 6, 1, false⟩, ⟨19633, 20657, 1024, 29, 5, 1, false⟩,
   ⟨20657, 21681, 1024, 28, 8, 0, false⟩, ⟨21681, 22705, 1024, 27, 6, 0, false⟩,
   ⟨22705, 23729, 1024, 26, 5, 0, false⟩, ⟨23729, 24753, 1024, 25, 5, 0, false⟩,
   ⟨24753, 25777, 1024, 24, 5, 0, false⟩, ⟨25777, 26801, 1024, 23, 4, 0, false⟩,
   ⟨26801, 27825, 1024, 22, 4, 0, false⟩, ⟨27825, 28849, 1024, 21, 4, 0, false⟩,
   ⟨28849, 30897, 1024, 20, 6, 1, false⟩, ⟨30897, 32945, 1024, 18, 6, 0, false⟩,
   ⟨32945, 34993, 1024, 16, 5, 0, false⟩, ⟨34993, 37041, 1024, 14, 5, 0, false⟩,
   ⟨37041, 39089, 1024, 12, 5, 0, false⟩, ⟨39089, 41137, 1024, 10, 5, 0, false⟩,
   ⟨41137, 43185, 1024, 8, 4, 0, false⟩, ⟨43185, 45233, 1024, 6, 4, 0, false⟩,
   ⟨90466, 94385, 2048, 4, 3, 0, false⟩, ⟨94385, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp040_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 4 48 1 98304 2048 6163 1024 pcp040_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od4_s1_69 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od4_s1 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 4
        6163 1024 98304 2048) :=
  pcp040_oddSeg 4 6163 1024 (by decide) 98304 2048 (by decide)
    pcp040_od4_s1_boxes rfl pcp040_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
