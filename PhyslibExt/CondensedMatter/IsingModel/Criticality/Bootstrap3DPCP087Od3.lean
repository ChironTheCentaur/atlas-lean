/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP087Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[87/64,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp087_od3_s0_0 :
    pcp087_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_1 :
    pcp087_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_2 :
    pcp087_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_3 :
    pcp087_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_4 :
    pcp087_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_5 :
    pcp087_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_6 :
    pcp087_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_7 :
    pcp087_odBoxOk 3
      ⟨270, 271, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_8 :
    pcp087_odBoxOk 3
      ⟨271, 272, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_9 :
    pcp087_odBoxOk 3
      ⟨272, 273, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_10 :
    pcp087_odBoxOk 3
      ⟨273, 274, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_11 :
    pcp087_odBoxOk 3
      ⟨274, 275, 64, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_12 :
    pcp087_odBoxOk 3
      ⟨550, 551, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp087_od3_s0_13 :
    pcp087_odBoxOk 3
      ⟨2204, 2205, 512, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp087_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 14, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 4, true⟩, ⟨270, 271, 64, 44, 14, 1, true⟩,
   ⟨271, 272, 64, 44, 14, 1, true⟩, ⟨272, 273, 64, 44, 15, 1, true⟩,
   ⟨273, 274, 64, 44, 14, 4, true⟩, ⟨274, 275, 64, 44, 16, 5, true⟩,
   ⟨550, 551, 128, 44, 16, 5, true⟩, ⟨2204, 2205, 512, 50, 17, 5, true⟩]
theorem pcp087_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 3 48 1 2205 512 128 32 pcp087_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od3_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 3
        128 32 2205 512) :=
  pcp087_oddSeg 3 128 32 (by decide) 2205 512 (by decide)
    pcp087_od3_s0_boxes rfl pcp087_od3_s0_ok

theorem pcp087_od3_s1_0 :
    pcp087_odBoxOk 3
      ⟨2581, 2583, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_1 :
    pcp087_odBoxOk 3
      ⟨2583, 2587, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_2 :
    pcp087_odBoxOk 3
      ⟨2587, 2591, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_3 :
    pcp087_odBoxOk 3
      ⟨2591, 2599, 512, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_4 :
    pcp087_odBoxOk 3
      ⟨2599, 2607, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_5 :
    pcp087_odBoxOk 3
      ⟨2607, 2615, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_6 :
    pcp087_odBoxOk 3
      ⟨2615, 2623, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_7 :
    pcp087_odBoxOk 3
      ⟨2623, 2631, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_8 :
    pcp087_odBoxOk 3
      ⟨2631, 2639, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_9 :
    pcp087_odBoxOk 3
      ⟨2639, 2655, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_10 :
    pcp087_odBoxOk 3
      ⟨2655, 2671, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_11 :
    pcp087_odBoxOk 3
      ⟨2671, 2687, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_12 :
    pcp087_odBoxOk 3
      ⟨2687, 2703, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_13 :
    pcp087_odBoxOk 3
      ⟨2703, 2719, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_14 :
    pcp087_odBoxOk 3
      ⟨2719, 2735, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_15 :
    pcp087_odBoxOk 3
      ⟨2735, 2751, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_16 :
    pcp087_odBoxOk 3
      ⟨2751, 2767, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_17 :
    pcp087_odBoxOk 3
      ⟨2767, 2799, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_18 :
    pcp087_odBoxOk 3
      ⟨2799, 2831, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_19 :
    pcp087_odBoxOk 3
      ⟨2831, 2863, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_20 :
    pcp087_odBoxOk 3
      ⟨2863, 2895, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_21 :
    pcp087_odBoxOk 3
      ⟨2895, 2927, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_22 :
    pcp087_odBoxOk 3
      ⟨2927, 2959, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_23 :
    pcp087_odBoxOk 3
      ⟨2959, 2991, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_24 :
    pcp087_odBoxOk 3
      ⟨2991, 3023, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_25 :
    pcp087_odBoxOk 3
      ⟨3023, 3087, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_26 :
    pcp087_odBoxOk 3
      ⟨3087, 3151, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_27 :
    pcp087_odBoxOk 3
      ⟨3151, 3215, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_28 :
    pcp087_odBoxOk 3
      ⟨3215, 3279, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_29 :
    pcp087_odBoxOk 3
      ⟨3279, 3343, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_30 :
    pcp087_odBoxOk 3
      ⟨3343, 3407, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_31 :
    pcp087_odBoxOk 3
      ⟨3407, 3471, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_32 :
    pcp087_odBoxOk 3
      ⟨3471, 3535, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_33 :
    pcp087_odBoxOk 3
      ⟨3535, 3599, 512, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_34 :
    pcp087_odBoxOk 3
      ⟨3599, 3727, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_35 :
    pcp087_odBoxOk 3
      ⟨3727, 3855, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_36 :
    pcp087_odBoxOk 3
      ⟨3855, 3983, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_37 :
    pcp087_odBoxOk 3
      ⟨3983, 4111, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_38 :
    pcp087_odBoxOk 3
      ⟨4111, 4239, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_39 :
    pcp087_odBoxOk 3
      ⟨4239, 4367, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_40 :
    pcp087_odBoxOk 3
      ⟨4367, 4495, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_41 :
    pcp087_odBoxOk 3
      ⟨4495, 4623, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_42 :
    pcp087_odBoxOk 3
      ⟨4623, 4751, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_43 :
    pcp087_odBoxOk 3
      ⟨4751, 4879, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_44 :
    pcp087_odBoxOk 3
      ⟨4879, 5135, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_45 :
    pcp087_odBoxOk 3
      ⟨5135, 5391, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_46 :
    pcp087_odBoxOk 3
      ⟨5391, 5647, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_47 :
    pcp087_odBoxOk 3
      ⟨5647, 5903, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_48 :
    pcp087_odBoxOk 3
      ⟨5903, 6159, 512, 37, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_49 :
    pcp087_odBoxOk 3
      ⟨6159, 6415, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_50 :
    pcp087_odBoxOk 3
      ⟨6415, 6671, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_51 :
    pcp087_odBoxOk 3
      ⟨6671, 6927, 512, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_52 :
    pcp087_odBoxOk 3
      ⟨6927, 7183, 512, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_53 :
    pcp087_odBoxOk 3
      ⟨7183, 7439, 512, 34, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_54 :
    pcp087_odBoxOk 3
      ⟨7439, 7695, 512, 34, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_55 :
    pcp087_odBoxOk 3
      ⟨7695, 7951, 512, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_56 :
    pcp087_odBoxOk 3
      ⟨7951, 8463, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_57 :
    pcp087_odBoxOk 3
      ⟨8463, 8975, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_58 :
    pcp087_odBoxOk 3
      ⟨8975, 9487, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_59 :
    pcp087_odBoxOk 3
      ⟨9487, 9999, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_60 :
    pcp087_odBoxOk 3
      ⟨9999, 10511, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_61 :
    pcp087_odBoxOk 3
      ⟨10511, 11023, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_62 :
    pcp087_odBoxOk 3
      ⟨11023, 11535, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_63 :
    pcp087_odBoxOk 3
      ⟨11535, 12047, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_64 :
    pcp087_odBoxOk 3
      ⟨12047, 12559, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_65 :
    pcp087_odBoxOk 3
      ⟨12559, 13071, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_66 :
    pcp087_odBoxOk 3
      ⟨13071, 13583, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_67 :
    pcp087_odBoxOk 3
      ⟨13583, 14607, 512, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_68 :
    pcp087_odBoxOk 3
      ⟨14607, 15631, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_69 :
    pcp087_odBoxOk 3
      ⟨15631, 16655, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_70 :
    pcp087_odBoxOk 3
      ⟨16655, 17679, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_71 :
    pcp087_odBoxOk 3
      ⟨17679, 18703, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_72 :
    pcp087_odBoxOk 3
      ⟨18703, 19727, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_73 :
    pcp087_odBoxOk 3
      ⟨19727, 20751, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_74 :
    pcp087_odBoxOk 3
      ⟨20751, 21775, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_75 :
    pcp087_odBoxOk 3
      ⟨21775, 22799, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od3_s1_76 :
    pcp087_odBoxOk 3
      ⟨22799, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp087_od3_s1_boxes : List OddFastBox :=
  [⟨2581, 2583, 512, 49, 15, 1, false⟩, ⟨2583, 2587, 512, 43, 15, 1, false⟩,
   ⟨2587, 2591, 512, 43, 14, 1, false⟩, ⟨2591, 2599, 512, 43, 16, 1, false⟩,
   ⟨2599, 2607, 512, 43, 14, 1, false⟩, ⟨2607, 2615, 512, 43, 13, 1, false⟩,
   ⟨2615, 2623, 512, 43, 13, 1, false⟩, ⟨2623, 2631, 512, 43, 12, 1, false⟩,
   ⟨2631, 2639, 512, 43, 12, 1, false⟩, ⟨2639, 2655, 512, 43, 14, 1, false⟩,
   ⟨2655, 2671, 512, 43, 13, 1, false⟩, ⟨2671, 2687, 512, 43, 12, 1, false⟩,
   ⟨2687, 2703, 512, 43, 12, 1, false⟩, ⟨2703, 2719, 512, 43, 11, 1, false⟩,
   ⟨2719, 2735, 512, 43, 11, 1, false⟩, ⟨2735, 2751, 512, 43, 10, 1, false⟩,
   ⟨2751, 2767, 512, 43, 10, 1, false⟩, ⟨2767, 2799, 512, 43, 13, 1, false⟩,
   ⟨2799, 2831, 512, 43, 11, 1, false⟩, ⟨2831, 2863, 512, 43, 10, 1, false⟩,
   ⟨2863, 2895, 512, 43, 10, 1, false⟩, ⟨2895, 2927, 512, 43, 10, 1, false⟩,
   ⟨2927, 2959, 512, 43, 9, 1, false⟩, ⟨2959, 2991, 512, 43, 9, 1, false⟩,
   ⟨2991, 3023, 512, 43, 8, 1, false⟩, ⟨3023, 3087, 512, 43, 12, 1, false⟩,
   ⟨3087, 3151, 512, 42, 9, 1, false⟩, ⟨3151, 3215, 512, 42, 9, 1, false⟩,
   ⟨3215, 3279, 512, 42, 8, 1, false⟩, ⟨3279, 3343, 512, 42, 8, 1, false⟩,
   ⟨3343, 3407, 512, 42, 7, 1, false⟩, ⟨3407, 3471, 512, 42, 7, 1, false⟩,
   ⟨3471, 3535, 512, 42, 7, 1, false⟩, ⟨3535, 3599, 512, 42, 6, 1, false⟩,
   ⟨3599, 3727, 512, 41, 9, 1, false⟩, ⟨3727, 3855, 512, 41, 8, 1, false⟩,
   ⟨3855, 3983, 512, 41, 7, 1, false⟩, ⟨3983, 4111, 512, 41, 7, 1, false⟩,
   ⟨4111, 4239, 512, 40, 6, 1, false⟩, ⟨4239, 4367, 512, 40, 6, 1, false⟩,
   ⟨4367, 4495, 512, 40, 6, 1, false⟩, ⟨4495, 4623, 512, 40, 5, 1, false⟩,
   ⟨4623, 4751, 512, 39, 5, 1, false⟩, ⟨4751, 4879, 512, 39, 5, 1, false⟩,
   ⟨4879, 5135, 512, 39, 8, 1, false⟩, ⟨5135, 5391, 512, 38, 7, 1, false⟩,
   ⟨5391, 5647, 512, 38, 6, 1, false⟩, ⟨5647, 5903, 512, 37, 6, 1, false⟩,
   ⟨5903, 6159, 512, 37, 8, 0, false⟩, ⟨6159, 6415, 512, 36, 6, 0, false⟩,
   ⟨6415, 6671, 512, 36, 5, 0, false⟩, ⟨6671, 6927, 512, 35, 5, 0, false⟩,
   ⟨6927, 7183, 512, 35, 4, 0, false⟩, ⟨7183, 7439, 512, 34, 4, 0, false⟩,
   ⟨7439, 7695, 512, 34, 4, 0, false⟩, ⟨7695, 7951, 512, 33, 4, 0, false⟩,
   ⟨7951, 8463, 512, 33, 6, 1, false⟩, ⟨8463, 8975, 512, 32, 6, 0, false⟩,
   ⟨8975, 9487, 512, 31, 5, 0, false⟩, ⟨9487, 9999, 512, 30, 5, 0, false⟩,
   ⟨9999, 10511, 512, 29, 5, 0, false⟩, ⟨10511, 11023, 512, 28, 4, 0, false⟩,
   ⟨11023, 11535, 512, 27, 4, 0, false⟩, ⟨11535, 12047, 512, 26, 4, 0, false⟩,
   ⟨12047, 12559, 512, 25, 4, 0, false⟩, ⟨12559, 13071, 512, 24, 4, 0, false⟩,
   ⟨13071, 13583, 512, 23, 4, 0, false⟩, ⟨13583, 14607, 512, 22, 7, 0, false⟩,
   ⟨14607, 15631, 512, 20, 6, 0, false⟩, ⟨15631, 16655, 512, 18, 5, 0, false⟩,
   ⟨16655, 17679, 512, 16, 5, 0, false⟩, ⟨17679, 18703, 512, 14, 5, 0, false⟩,
   ⟨18703, 19727, 512, 12, 4, 0, false⟩, ⟨19727, 20751, 512, 10, 4, 0, false⟩,
   ⟨20751, 21775, 512, 8, 4, 0, false⟩, ⟨21775, 22799, 512, 6, 4, 0, false⟩,
   ⟨22799, 24576, 512, 4, 4, 0, false⟩]
theorem pcp087_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 3 48 1 24576 512 2581 512 pcp087_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od3_s1_76 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od3_s1 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 3
        2581 512 24576 512) :=
  pcp087_oddSeg 3 2581 512 (by decide) 24576 512 (by decide)
    pcp087_od3_s1_boxes rfl pcp087_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
