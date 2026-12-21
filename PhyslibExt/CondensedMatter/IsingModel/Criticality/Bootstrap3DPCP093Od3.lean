/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP093Core

/-!
# Parent Odd Continuum Chunk 3 for `[509/1000,1021/2000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp093_od3_s0_0 :
    pcp093_odBoxOk 3
      ⟨128, 129, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od3_s0_1 :
    pcp093_odBoxOk 3
      ⟨258, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od3_s0_2 :
    pcp093_odBoxOk 3
      ⟨259, 260, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp093_od3_s0_3 :
    pcp093_odBoxOk 3
      ⟨2080, 2081, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp093_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 16, 1, true⟩, ⟨258, 259, 64, 44, 15, 1, true⟩,
   ⟨259, 260, 64, 44, 17, 4, true⟩, ⟨2080, 2081, 512, 50, 16, 5, true⟩]
theorem pcp093_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 3 48 1 2081 512 128 32 pcp093_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp093_od3_s0 :
    OnRect 1018 1021 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 3
        128 32 2081 512) :=
  pcp093_oddSeg 3 128 32 (by decide) 2081 512 (by decide)
    pcp093_od3_s0_boxes rfl pcp093_od3_s0_ok

theorem pcp093_od3_s1_0 :
    pcp093_odBoxOk 3
      ⟨2425, 2427, 512, 50, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_1 :
    pcp093_odBoxOk 3
      ⟨2427, 2431, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_2 :
    pcp093_odBoxOk 3
      ⟨2431, 2439, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_3 :
    pcp093_odBoxOk 3
      ⟨2439, 2447, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_4 :
    pcp093_odBoxOk 3
      ⟨2447, 2463, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_5 :
    pcp093_odBoxOk 3
      ⟨2463, 2479, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_6 :
    pcp093_odBoxOk 3
      ⟨2479, 2495, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_7 :
    pcp093_odBoxOk 3
      ⟨2495, 2511, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_8 :
    pcp093_odBoxOk 3
      ⟨2511, 2527, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_9 :
    pcp093_odBoxOk 3
      ⟨2527, 2559, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_10 :
    pcp093_odBoxOk 3
      ⟨2559, 2591, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_11 :
    pcp093_odBoxOk 3
      ⟨2591, 2623, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_12 :
    pcp093_odBoxOk 3
      ⟨2623, 2655, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_13 :
    pcp093_odBoxOk 3
      ⟨2655, 2687, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_14 :
    pcp093_odBoxOk 3
      ⟨2687, 2719, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_15 :
    pcp093_odBoxOk 3
      ⟨2719, 2751, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_16 :
    pcp093_odBoxOk 3
      ⟨2751, 2783, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_17 :
    pcp093_odBoxOk 3
      ⟨2783, 2815, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_18 :
    pcp093_odBoxOk 3
      ⟨2815, 2879, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_19 :
    pcp093_odBoxOk 3
      ⟨2879, 2943, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_20 :
    pcp093_odBoxOk 3
      ⟨2943, 3007, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_21 :
    pcp093_odBoxOk 3
      ⟨3007, 3071, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_22 :
    pcp093_odBoxOk 3
      ⟨3071, 3135, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_23 :
    pcp093_odBoxOk 3
      ⟨3135, 3199, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_24 :
    pcp093_odBoxOk 3
      ⟨3199, 3263, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_25 :
    pcp093_odBoxOk 3
      ⟨3263, 3327, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_26 :
    pcp093_odBoxOk 3
      ⟨3327, 3391, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_27 :
    pcp093_odBoxOk 3
      ⟨3391, 3455, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_28 :
    pcp093_odBoxOk 3
      ⟨3455, 3519, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_29 :
    pcp093_odBoxOk 3
      ⟨3519, 3583, 512, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_30 :
    pcp093_odBoxOk 3
      ⟨3583, 3711, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_31 :
    pcp093_odBoxOk 3
      ⟨3711, 3839, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_32 :
    pcp093_odBoxOk 3
      ⟨3839, 3967, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_33 :
    pcp093_odBoxOk 3
      ⟨3967, 4095, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_34 :
    pcp093_odBoxOk 3
      ⟨4095, 4223, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_35 :
    pcp093_odBoxOk 3
      ⟨4223, 4351, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_36 :
    pcp093_odBoxOk 3
      ⟨4351, 4479, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_37 :
    pcp093_odBoxOk 3
      ⟨4479, 4607, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_38 :
    pcp093_odBoxOk 3
      ⟨4607, 4735, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_39 :
    pcp093_odBoxOk 3
      ⟨4735, 4863, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_40 :
    pcp093_odBoxOk 3
      ⟨4863, 4991, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_41 :
    pcp093_odBoxOk 3
      ⟨4991, 5119, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_42 :
    pcp093_odBoxOk 3
      ⟨5119, 5375, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_43 :
    pcp093_odBoxOk 3
      ⟨5375, 5631, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_44 :
    pcp093_odBoxOk 3
      ⟨5631, 5887, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_45 :
    pcp093_odBoxOk 3
      ⟨5887, 6143, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_46 :
    pcp093_odBoxOk 3
      ⟨6143, 6399, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_47 :
    pcp093_odBoxOk 3
      ⟨6399, 6655, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_48 :
    pcp093_odBoxOk 3
      ⟨6655, 6911, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_49 :
    pcp093_odBoxOk 3
      ⟨6911, 7167, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_50 :
    pcp093_odBoxOk 3
      ⟨7167, 7423, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_51 :
    pcp093_odBoxOk 3
      ⟨7423, 7679, 512, 34, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_52 :
    pcp093_odBoxOk 3
      ⟨7679, 7935, 512, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_53 :
    pcp093_odBoxOk 3
      ⟨7935, 8191, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_54 :
    pcp093_odBoxOk 3
      ⟨8191, 8703, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_55 :
    pcp093_odBoxOk 3
      ⟨8703, 9215, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_56 :
    pcp093_odBoxOk 3
      ⟨9215, 9727, 512, 31, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_57 :
    pcp093_odBoxOk 3
      ⟨9727, 10239, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_58 :
    pcp093_odBoxOk 3
      ⟨10239, 10751, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_59 :
    pcp093_odBoxOk 3
      ⟨10751, 11263, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_60 :
    pcp093_odBoxOk 3
      ⟨11263, 11775, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_61 :
    pcp093_odBoxOk 3
      ⟨11775, 12287, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_62 :
    pcp093_odBoxOk 3
      ⟨12287, 12799, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_63 :
    pcp093_odBoxOk 3
      ⟨12799, 13311, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_64 :
    pcp093_odBoxOk 3
      ⟨13311, 13823, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_65 :
    pcp093_odBoxOk 3
      ⟨13823, 14335, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_66 :
    pcp093_odBoxOk 3
      ⟨14335, 15359, 512, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_67 :
    pcp093_odBoxOk 3
      ⟨15359, 16383, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_68 :
    pcp093_odBoxOk 3
      ⟨16383, 17407, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_69 :
    pcp093_odBoxOk 3
      ⟨17407, 18431, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_70 :
    pcp093_odBoxOk 3
      ⟨18431, 19455, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_71 :
    pcp093_odBoxOk 3
      ⟨19455, 20479, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_72 :
    pcp093_odBoxOk 3
      ⟨20479, 21503, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_73 :
    pcp093_odBoxOk 3
      ⟨21503, 22527, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_74 :
    pcp093_odBoxOk 3
      ⟨22527, 23551, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od3_s1_75 :
    pcp093_odBoxOk 3
      ⟨23551, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp093_od3_s1_boxes : List OddFastBox :=
  [⟨2425, 2427, 512, 50, 15, 2, false⟩, ⟨2427, 2431, 512, 44, 15, 1, false⟩,
   ⟨2431, 2439, 512, 44, 13, 1, false⟩, ⟨2439, 2447, 512, 44, 12, 1, false⟩,
   ⟨2447, 2463, 512, 44, 13, 1, false⟩, ⟨2463, 2479, 512, 44, 11, 1, false⟩,
   ⟨2479, 2495, 512, 44, 11, 1, false⟩, ⟨2495, 2511, 512, 44, 11, 1, false⟩,
   ⟨2511, 2527, 512, 44, 10, 1, false⟩, ⟨2527, 2559, 512, 44, 12, 1, false⟩,
   ⟨2559, 2591, 512, 44, 11, 1, false⟩, ⟨2591, 2623, 512, 43, 10, 1, false⟩,
   ⟨2623, 2655, 512, 43, 10, 1, false⟩, ⟨2655, 2687, 512, 43, 9, 1, false⟩,
   ⟨2687, 2719, 512, 43, 9, 1, false⟩, ⟨2719, 2751, 512, 43, 9, 1, false⟩,
   ⟨2751, 2783, 512, 43, 9, 1, false⟩, ⟨2783, 2815, 512, 43, 8, 1, false⟩,
   ⟨2815, 2879, 512, 43, 11, 1, false⟩, ⟨2879, 2943, 512, 43, 9, 1, false⟩,
   ⟨2943, 3007, 512, 43, 9, 1, false⟩, ⟨3007, 3071, 512, 43, 8, 1, false⟩,
   ⟨3071, 3135, 512, 43, 8, 1, false⟩, ⟨3135, 3199, 512, 42, 8, 1, false⟩,
   ⟨3199, 3263, 512, 42, 7, 1, false⟩, ⟨3263, 3327, 512, 42, 7, 1, false⟩,
   ⟨3327, 3391, 512, 42, 7, 1, false⟩, ⟨3391, 3455, 512, 42, 7, 1, false⟩,
   ⟨3455, 3519, 512, 42, 7, 1, false⟩, ⟨3519, 3583, 512, 42, 6, 1, false⟩,
   ⟨3583, 3711, 512, 42, 9, 1, false⟩, ⟨3711, 3839, 512, 41, 7, 1, false⟩,
   ⟨3839, 3967, 512, 41, 7, 1, false⟩, ⟨3967, 4095, 512, 41, 7, 1, false⟩,
   ⟨4095, 4223, 512, 41, 6, 1, false⟩, ⟨4223, 4351, 512, 40, 6, 1, false⟩,
   ⟨4351, 4479, 512, 40, 6, 1, false⟩, ⟨4479, 4607, 512, 40, 6, 1, false⟩,
   ⟨4607, 4735, 512, 40, 5, 1, false⟩, ⟨4735, 4863, 512, 39, 5, 1, false⟩,
   ⟨4863, 4991, 512, 39, 5, 1, false⟩, ⟨4991, 5119, 512, 39, 5, 1, false⟩,
   ⟨5119, 5375, 512, 39, 8, 1, false⟩, ⟨5375, 5631, 512, 38, 7, 1, false⟩,
   ⟨5631, 5887, 512, 38, 6, 1, false⟩, ⟨5887, 6143, 512, 37, 5, 1, false⟩,
   ⟨6143, 6399, 512, 37, 5, 1, false⟩, ⟨6399, 6655, 512, 36, 5, 1, false⟩,
   ⟨6655, 6911, 512, 36, 5, 1, false⟩, ⟨6911, 7167, 512, 35, 5, 1, false⟩,
   ⟨7167, 7423, 512, 35, 5, 1, false⟩, ⟨7423, 7679, 512, 34, 10, 0, false⟩,
   ⟨7679, 7935, 512, 34, 5, 0, false⟩, ⟨7935, 8191, 512, 33, 5, 0, false⟩,
   ⟨8191, 8703, 512, 33, 7, 1, false⟩, ⟨8703, 9215, 512, 32, 6, 1, false⟩,
   ⟨9215, 9727, 512, 31, 8, 0, false⟩, ⟨9727, 10239, 512, 30, 6, 0, false⟩,
   ⟨10239, 10751, 512, 29, 5, 0, false⟩, ⟨10751, 11263, 512, 28, 5, 0, false⟩,
   ⟨11263, 11775, 512, 27, 5, 0, false⟩, ⟨11775, 12287, 512, 26, 4, 0, false⟩,
   ⟨12287, 12799, 512, 25, 4, 0, false⟩, ⟨12799, 13311, 512, 24, 4, 0, false⟩,
   ⟨13311, 13823, 512, 23, 4, 0, false⟩, ⟨13823, 14335, 512, 22, 4, 0, false⟩,
   ⟨14335, 15359, 512, 21, 7, 0, false⟩, ⟨15359, 16383, 512, 19, 5, 0, false⟩,
   ⟨16383, 17407, 512, 17, 5, 0, false⟩, ⟨17407, 18431, 512, 15, 5, 0, false⟩,
   ⟨18431, 19455, 512, 13, 5, 0, false⟩, ⟨19455, 20479, 512, 11, 4, 0, false⟩,
   ⟨20479, 21503, 512, 9, 4, 0, false⟩, ⟨21503, 22527, 512, 7, 4, 0, false⟩,
   ⟨22527, 23551, 512, 5, 4, 0, false⟩, ⟨23551, 24576, 512, 3, 3, 0, false⟩]
theorem pcp093_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 3 48 1 24576 512 2425 512 pcp093_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od3_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp093_od3_s1 :
    OnRect 1018 1021 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 3
        2425 512 24576 512) :=
  pcp093_oddSeg 3 2425 512 (by decide) 24576 512 (by decide)
    pcp093_od3_s1_boxes rfl pcp093_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
