/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP085Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[253/200,51/40]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp085_od4_s0_0 :
    pcp085_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_1 :
    pcp085_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_2 :
    pcp085_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_3 :
    pcp085_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_4 :
    pcp085_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_5 :
    pcp085_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_6 :
    pcp085_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_7 :
    pcp085_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_8 :
    pcp085_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_9 :
    pcp085_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_10 :
    pcp085_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_11 :
    pcp085_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_12 :
    pcp085_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_13 :
    pcp085_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_14 :
    pcp085_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_15 :
    pcp085_odBoxOk 4
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_16 :
    pcp085_odBoxOk 4
      ⟨187, 188, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_17 :
    pcp085_odBoxOk 4
      ⟨376, 377, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_18 :
    pcp085_odBoxOk 4
      ⟨377, 378, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_19 :
    pcp085_odBoxOk 4
      ⟨378, 379, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_20 :
    pcp085_odBoxOk 4
      ⟨758, 759, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_21 :
    pcp085_odBoxOk 4
      ⟨759, 760, 128, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_22 :
    pcp085_odBoxOk 4
      ⟨1520, 1521, 256, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_23 :
    pcp085_odBoxOk 4
      ⟨3042, 3043, 512, 49, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_24 :
    pcp085_odBoxOk 4
      ⟨3043, 3044, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s0_25 :
    pcp085_odBoxOk 4
      ⟨6088, 6089, 1024, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp085_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 12, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 12, 1, false⟩, ⟨90, 91, 16, 43, 13, 1, false⟩,
   ⟨182, 183, 32, 43, 10, 1, false⟩, ⟨183, 184, 32, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 11, 1, false⟩, ⟨185, 186, 32, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 12, 1, false⟩, ⟨187, 188, 32, 43, 14, 1, false⟩,
   ⟨376, 377, 64, 43, 13, 1, false⟩, ⟨377, 378, 64, 43, 13, 1, false⟩,
   ⟨378, 379, 64, 43, 15, 1, false⟩, ⟨758, 759, 128, 43, 15, 1, false⟩,
   ⟨759, 760, 128, 43, 15, 2, false⟩, ⟨1520, 1521, 256, 49, 15, 2, false⟩,
   ⟨3042, 3043, 512, 49, 15, 2, false⟩, ⟨3043, 3044, 512, 49, 17, 2, false⟩,
   ⟨6088, 6089, 1024, 49, 17, 2, false⟩]
theorem pcp085_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 4 48 1 6089 1024 80 16 pcp085_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp085_od4_s0 :
    OnRect 1024 1027 2530 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp085_alpha 48 1 4
        80 16 6089 1024) :=
  pcp085_oddSeg 4 80 16 (by decide) 6089 1024 (by decide)
    pcp085_od4_s0_boxes rfl pcp085_od4_s0_ok

theorem pcp085_od4_s1_0 :
    pcp085_odBoxOk 4
      ⟨6121, 6123, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_1 :
    pcp085_odBoxOk 4
      ⟨6123, 6127, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_2 :
    pcp085_odBoxOk 4
      ⟨6127, 6135, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_3 :
    pcp085_odBoxOk 4
      ⟨6135, 6151, 1024, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_4 :
    pcp085_odBoxOk 4
      ⟨6151, 6167, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_5 :
    pcp085_odBoxOk 4
      ⟨6167, 6183, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_6 :
    pcp085_odBoxOk 4
      ⟨6183, 6215, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_7 :
    pcp085_odBoxOk 4
      ⟨6215, 6247, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_8 :
    pcp085_odBoxOk 4
      ⟨6247, 6279, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_9 :
    pcp085_odBoxOk 4
      ⟨6279, 6311, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_10 :
    pcp085_odBoxOk 4
      ⟨6311, 6375, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_11 :
    pcp085_odBoxOk 4
      ⟨6375, 6439, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_12 :
    pcp085_odBoxOk 4
      ⟨6439, 6503, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_13 :
    pcp085_odBoxOk 4
      ⟨6503, 6567, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_14 :
    pcp085_odBoxOk 4
      ⟨6567, 6631, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_15 :
    pcp085_odBoxOk 4
      ⟨6631, 6695, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_16 :
    pcp085_odBoxOk 4
      ⟨6695, 6823, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_17 :
    pcp085_odBoxOk 4
      ⟨6823, 6951, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_18 :
    pcp085_odBoxOk 4
      ⟨6951, 7079, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_19 :
    pcp085_odBoxOk 4
      ⟨7079, 7207, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_20 :
    pcp085_odBoxOk 4
      ⟨7207, 7335, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_21 :
    pcp085_odBoxOk 4
      ⟨7335, 7463, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_22 :
    pcp085_odBoxOk 4
      ⟨7463, 7591, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_23 :
    pcp085_odBoxOk 4
      ⟨7591, 7719, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_24 :
    pcp085_odBoxOk 4
      ⟨7719, 7847, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_25 :
    pcp085_odBoxOk 4
      ⟨7847, 8103, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_26 :
    pcp085_odBoxOk 4
      ⟨8103, 8359, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_27 :
    pcp085_odBoxOk 4
      ⟨8359, 8615, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_28 :
    pcp085_odBoxOk 4
      ⟨8615, 8871, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_29 :
    pcp085_odBoxOk 4
      ⟨8871, 9127, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_30 :
    pcp085_odBoxOk 4
      ⟨9127, 9383, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_31 :
    pcp085_odBoxOk 4
      ⟨9383, 9639, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_32 :
    pcp085_odBoxOk 4
      ⟨9639, 9895, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_33 :
    pcp085_odBoxOk 4
      ⟨9895, 10151, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_34 :
    pcp085_odBoxOk 4
      ⟨10151, 10407, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_35 :
    pcp085_odBoxOk 4
      ⟨10407, 10663, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_36 :
    pcp085_odBoxOk 4
      ⟨10663, 10919, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_37 :
    pcp085_odBoxOk 4
      ⟨10919, 11175, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_38 :
    pcp085_odBoxOk 4
      ⟨11175, 11431, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_39 :
    pcp085_odBoxOk 4
      ⟨11431, 11943, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_40 :
    pcp085_odBoxOk 4
      ⟨11943, 12455, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_41 :
    pcp085_odBoxOk 4
      ⟨12455, 12967, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_42 :
    pcp085_odBoxOk 4
      ⟨12967, 13479, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_43 :
    pcp085_odBoxOk 4
      ⟨13479, 13991, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_44 :
    pcp085_odBoxOk 4
      ⟨13991, 14503, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_45 :
    pcp085_odBoxOk 4
      ⟨14503, 15015, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_46 :
    pcp085_odBoxOk 4
      ⟨15015, 15527, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_47 :
    pcp085_odBoxOk 4
      ⟨15527, 16039, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_48 :
    pcp085_odBoxOk 4
      ⟨16039, 16551, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_49 :
    pcp085_odBoxOk 4
      ⟨16551, 17063, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_50 :
    pcp085_odBoxOk 4
      ⟨17063, 17575, 1024, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_51 :
    pcp085_odBoxOk 4
      ⟨17575, 18599, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_52 :
    pcp085_odBoxOk 4
      ⟨18599, 19623, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_53 :
    pcp085_odBoxOk 4
      ⟨19623, 20647, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_54 :
    pcp085_odBoxOk 4
      ⟨20647, 21671, 1024, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_55 :
    pcp085_odBoxOk 4
      ⟨21671, 22695, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_56 :
    pcp085_odBoxOk 4
      ⟨22695, 23719, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_57 :
    pcp085_odBoxOk 4
      ⟨23719, 24743, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_58 :
    pcp085_odBoxOk 4
      ⟨24743, 25767, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_59 :
    pcp085_odBoxOk 4
      ⟨25767, 26791, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_60 :
    pcp085_odBoxOk 4
      ⟨26791, 27815, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_61 :
    pcp085_odBoxOk 4
      ⟨27815, 28839, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_62 :
    pcp085_odBoxOk 4
      ⟨28839, 30887, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_63 :
    pcp085_odBoxOk 4
      ⟨30887, 32935, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_64 :
    pcp085_odBoxOk 4
      ⟨32935, 34983, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_65 :
    pcp085_odBoxOk 4
      ⟨34983, 37031, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_66 :
    pcp085_odBoxOk 4
      ⟨37031, 39079, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_67 :
    pcp085_odBoxOk 4
      ⟨39079, 41127, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_68 :
    pcp085_odBoxOk 4
      ⟨41127, 43175, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_69 :
    pcp085_odBoxOk 4
      ⟨43175, 45223, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_70 :
    pcp085_odBoxOk 4
      ⟨90446, 94375, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp085_od4_s1_71 :
    pcp085_odBoxOk 4
      ⟨94375, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp085_od4_s1_boxes : List OddFastBox :=
  [⟨6121, 6123, 1024, 49, 17, 1, false⟩, ⟨6123, 6127, 1024, 49, 16, 1, false⟩,
   ⟨6127, 6135, 1024, 43, 15, 1, false⟩, ⟨6135, 6151, 1024, 43, 15, 2, false⟩,
   ⟨6151, 6167, 1024, 42, 13, 1, false⟩, ⟨6167, 6183, 1024, 42, 13, 1, false⟩,
   ⟨6183, 6215, 1024, 42, 14, 1, false⟩, ⟨6215, 6247, 1024, 42, 12, 1, false⟩,
   ⟨6247, 6279, 1024, 42, 11, 1, false⟩, ⟨6279, 6311, 1024, 42, 11, 1, false⟩,
   ⟨6311, 6375, 1024, 42, 13, 1, false⟩, ⟨6375, 6439, 1024, 42, 11, 1, false⟩,
   ⟨6439, 6503, 1024, 42, 10, 1, false⟩, ⟨6503, 6567, 1024, 42, 9, 1, false⟩,
   ⟨6567, 6631, 1024, 42, 9, 1, false⟩, ⟨6631, 6695, 1024, 42, 9, 1, false⟩,
   ⟨6695, 6823, 1024, 42, 11, 1, false⟩, ⟨6823, 6951, 1024, 42, 9, 1, false⟩,
   ⟨6951, 7079, 1024, 42, 9, 1, false⟩, ⟨7079, 7207, 1024, 42, 8, 1, false⟩,
   ⟨7207, 7335, 1024, 41, 8, 1, false⟩, ⟨7335, 7463, 1024, 41, 7, 1, false⟩,
   ⟨7463, 7591, 1024, 41, 7, 1, false⟩, ⟨7591, 7719, 1024, 41, 7, 1, false⟩,
   ⟨7719, 7847, 1024, 41, 7, 1, false⟩, ⟨7847, 8103, 1024, 41, 9, 1, false⟩,
   ⟨8103, 8359, 1024, 41, 8, 1, false⟩, ⟨8359, 8615, 1024, 40, 7, 1, false⟩,
   ⟨8615, 8871, 1024, 40, 7, 1, false⟩, ⟨8871, 9127, 1024, 40, 7, 1, false⟩,
   ⟨9127, 9383, 1024, 40, 7, 1, false⟩, ⟨9383, 9639, 1024, 39, 6, 1, false⟩,
   ⟨9639, 9895, 1024, 39, 6, 1, false⟩, ⟨9895, 10151, 1024, 39, 6, 1, false⟩,
   ⟨10151, 10407, 1024, 39, 6, 1, false⟩, ⟨10407, 10663, 1024, 38, 5, 1, false⟩,
   ⟨10663, 10919, 1024, 38, 5, 1, false⟩, ⟨10919, 11175, 1024, 38, 5, 1, false⟩,
   ⟨11175, 11431, 1024, 38, 5, 1, false⟩, ⟨11431, 11943, 1024, 37, 8, 1, false⟩,
   ⟨11943, 12455, 1024, 37, 7, 1, false⟩, ⟨12455, 12967, 1024, 36, 6, 1, false⟩,
   ⟨12967, 13479, 1024, 36, 6, 1, false⟩, ⟨13479, 13991, 1024, 35, 5, 1, false⟩,
   ⟨13991, 14503, 1024, 35, 5, 1, false⟩, ⟨14503, 15015, 1024, 34, 5, 1, false⟩,
   ⟨15015, 15527, 1024, 34, 5, 1, false⟩, ⟨15527, 16039, 1024, 33, 5, 1, false⟩,
   ⟨16039, 16551, 1024, 33, 5, 1, false⟩, ⟨16551, 17063, 1024, 32, 5, 1, false⟩,
   ⟨17063, 17575, 1024, 32, 4, 1, false⟩, ⟨17575, 18599, 1024, 31, 7, 1, false⟩,
   ⟨18599, 19623, 1024, 30, 6, 1, false⟩, ⟨19623, 20647, 1024, 29, 5, 1, false⟩,
   ⟨20647, 21671, 1024, 28, 8, 0, false⟩, ⟨21671, 22695, 1024, 27, 6, 0, false⟩,
   ⟨22695, 23719, 1024, 26, 5, 0, false⟩, ⟨23719, 24743, 1024, 25, 5, 0, false⟩,
   ⟨24743, 25767, 1024, 24, 5, 0, false⟩, ⟨25767, 26791, 1024, 23, 4, 0, false⟩,
   ⟨26791, 27815, 1024, 22, 4, 0, false⟩, ⟨27815, 28839, 1024, 21, 4, 0, false⟩,
   ⟨28839, 30887, 1024, 20, 6, 1, false⟩, ⟨30887, 32935, 1024, 18, 6, 0, false⟩,
   ⟨32935, 34983, 1024, 16, 5, 0, false⟩, ⟨34983, 37031, 1024, 14, 5, 0, false⟩,
   ⟨37031, 39079, 1024, 12, 5, 0, false⟩, ⟨39079, 41127, 1024, 10, 5, 0, false⟩,
   ⟨41127, 43175, 1024, 8, 4, 0, false⟩, ⟨43175, 45223, 1024, 6, 4, 0, false⟩,
   ⟨90446, 94375, 2048, 4, 3, 0, false⟩, ⟨94375, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp085_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp085_pPos pcp085_pNeg pcp085_pPosCol pcp085_pNegCol
      1024 1027 2530 2550 2000 4 48 1 98304 2048 6121 1024 pcp085_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp085_od4_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp085_od4_s1 :
    OnRect 1024 1027 2530 2550 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp085_alpha 48 1 4
        6121 1024 98304 2048) :=
  pcp085_oddSeg 4 6121 1024 (by decide) 98304 2048 (by decide)
    pcp085_od4_s1_boxes rfl pcp085_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
