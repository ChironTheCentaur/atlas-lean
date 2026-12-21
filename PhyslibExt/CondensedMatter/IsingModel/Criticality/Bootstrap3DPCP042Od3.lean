/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 3 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od3_s0_0 :
    pcp042_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od3_s0_1 :
    pcp042_odBoxOk 3
      ⟨257, 258, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od3_s0_2 :
    pcp042_odBoxOk 3
      ⟨516, 517, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od3_s0_3 :
    pcp042_odBoxOk 3
      ⟨517, 518, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp042_od3_s0_4 :
    pcp042_odBoxOk 3
      ⟨2072, 2073, 512, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp042_od3_s0_boxes : List OddFastBox :=
  [⟨256, 257, 64, 44, 14, 4, true⟩, ⟨257, 258, 64, 44, 16, 4, true⟩,
   ⟨516, 517, 128, 44, 15, 4, true⟩, ⟨517, 518, 128, 44, 16, 5, true⟩,
   ⟨2072, 2073, 512, 50, 18, 5, true⟩]
theorem pcp042_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 3 48 1 2073 512 256 64 pcp042_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od3_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 3
        256 64 2073 512) :=
  pcp042_oddSeg 3 256 64 (by decide) 2073 512 (by decide)
    pcp042_od3_s0_boxes rfl pcp042_od3_s0_ok

theorem pcp042_od3_s1_0 :
    pcp042_odBoxOk 3
      ⟨2713, 2715, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_1 :
    pcp042_odBoxOk 3
      ⟨2715, 2719, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_2 :
    pcp042_odBoxOk 3
      ⟨2719, 2727, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_3 :
    pcp042_odBoxOk 3
      ⟨2727, 2743, 512, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_4 :
    pcp042_odBoxOk 3
      ⟨2743, 2759, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_5 :
    pcp042_odBoxOk 3
      ⟨2759, 2775, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_6 :
    pcp042_odBoxOk 3
      ⟨2775, 2791, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_7 :
    pcp042_odBoxOk 3
      ⟨2791, 2823, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_8 :
    pcp042_odBoxOk 3
      ⟨2823, 2855, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_9 :
    pcp042_odBoxOk 3
      ⟨2855, 2887, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_10 :
    pcp042_odBoxOk 3
      ⟨2887, 2919, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_11 :
    pcp042_odBoxOk 3
      ⟨2919, 2951, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_12 :
    pcp042_odBoxOk 3
      ⟨2951, 2983, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_13 :
    pcp042_odBoxOk 3
      ⟨2983, 3015, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_14 :
    pcp042_odBoxOk 3
      ⟨3015, 3079, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_15 :
    pcp042_odBoxOk 3
      ⟨3079, 3143, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_16 :
    pcp042_odBoxOk 3
      ⟨3143, 3207, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_17 :
    pcp042_odBoxOk 3
      ⟨3207, 3271, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_18 :
    pcp042_odBoxOk 3
      ⟨3271, 3335, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_19 :
    pcp042_odBoxOk 3
      ⟨3335, 3399, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_20 :
    pcp042_odBoxOk 3
      ⟨3399, 3463, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_21 :
    pcp042_odBoxOk 3
      ⟨3463, 3591, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_22 :
    pcp042_odBoxOk 3
      ⟨3591, 3719, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_23 :
    pcp042_odBoxOk 3
      ⟨3719, 3847, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_24 :
    pcp042_odBoxOk 3
      ⟨3847, 3975, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_25 :
    pcp042_odBoxOk 3
      ⟨3975, 4103, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_26 :
    pcp042_odBoxOk 3
      ⟨4103, 4231, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_27 :
    pcp042_odBoxOk 3
      ⟨4231, 4359, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_28 :
    pcp042_odBoxOk 3
      ⟨4359, 4487, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_29 :
    pcp042_odBoxOk 3
      ⟨4487, 4743, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_30 :
    pcp042_odBoxOk 3
      ⟨4743, 4999, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_31 :
    pcp042_odBoxOk 3
      ⟨4999, 5255, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_32 :
    pcp042_odBoxOk 3
      ⟨5255, 5511, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_33 :
    pcp042_odBoxOk 3
      ⟨5511, 5767, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_34 :
    pcp042_odBoxOk 3
      ⟨5767, 6023, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_35 :
    pcp042_odBoxOk 3
      ⟨6023, 6279, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_36 :
    pcp042_odBoxOk 3
      ⟨6279, 6535, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_37 :
    pcp042_odBoxOk 3
      ⟨6535, 7047, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_38 :
    pcp042_odBoxOk 3
      ⟨7047, 7559, 512, 35, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_39 :
    pcp042_odBoxOk 3
      ⟨7559, 8071, 512, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_40 :
    pcp042_odBoxOk 3
      ⟨8071, 8583, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_41 :
    pcp042_odBoxOk 3
      ⟨8583, 9095, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_42 :
    pcp042_odBoxOk 3
      ⟨9095, 9607, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_43 :
    pcp042_odBoxOk 3
      ⟨9607, 10119, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_44 :
    pcp042_odBoxOk 3
      ⟨10119, 10631, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_45 :
    pcp042_odBoxOk 3
      ⟨10631, 11655, 512, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_46 :
    pcp042_odBoxOk 3
      ⟨11655, 12679, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_47 :
    pcp042_odBoxOk 3
      ⟨12679, 13703, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_48 :
    pcp042_odBoxOk 3
      ⟨13703, 14727, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_49 :
    pcp042_odBoxOk 3
      ⟨14727, 15751, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_50 :
    pcp042_odBoxOk 3
      ⟨15751, 16775, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_51 :
    pcp042_odBoxOk 3
      ⟨16775, 17799, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_52 :
    pcp042_odBoxOk 3
      ⟨17799, 19847, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_53 :
    pcp042_odBoxOk 3
      ⟨19847, 21895, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_54 :
    pcp042_odBoxOk 3
      ⟨21895, 23943, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od3_s1_55 :
    pcp042_odBoxOk 3
      ⟨23943, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od3_s1_boxes : List OddFastBox :=
  [⟨2713, 2715, 512, 49, 14, 1, false⟩, ⟨2715, 2719, 512, 43, 14, 1, false⟩,
   ⟨2719, 2727, 512, 43, 13, 1, false⟩, ⟨2727, 2743, 512, 43, 15, 1, false⟩,
   ⟨2743, 2759, 512, 43, 12, 1, false⟩, ⟨2759, 2775, 512, 43, 12, 1, false⟩,
   ⟨2775, 2791, 512, 43, 11, 1, false⟩, ⟨2791, 2823, 512, 43, 14, 1, false⟩,
   ⟨2823, 2855, 512, 43, 11, 1, false⟩, ⟨2855, 2887, 512, 43, 11, 1, false⟩,
   ⟨2887, 2919, 512, 43, 10, 1, false⟩, ⟨2919, 2951, 512, 43, 10, 1, false⟩,
   ⟨2951, 2983, 512, 43, 9, 1, false⟩, ⟨2983, 3015, 512, 43, 9, 1, false⟩,
   ⟨3015, 3079, 512, 43, 11, 1, false⟩, ⟨3079, 3143, 512, 42, 9, 1, false⟩,
   ⟨3143, 3207, 512, 42, 9, 1, false⟩, ⟨3207, 3271, 512, 42, 8, 1, false⟩,
   ⟨3271, 3335, 512, 42, 8, 1, false⟩, ⟨3335, 3399, 512, 42, 8, 1, false⟩,
   ⟨3399, 3463, 512, 42, 7, 1, false⟩, ⟨3463, 3591, 512, 42, 9, 1, false⟩,
   ⟨3591, 3719, 512, 41, 8, 1, false⟩, ⟨3719, 3847, 512, 41, 7, 1, false⟩,
   ⟨3847, 3975, 512, 41, 7, 1, false⟩, ⟨3975, 4103, 512, 41, 6, 1, false⟩,
   ⟨4103, 4231, 512, 40, 6, 1, false⟩, ⟨4231, 4359, 512, 40, 6, 1, false⟩,
   ⟨4359, 4487, 512, 40, 6, 1, false⟩, ⟨4487, 4743, 512, 40, 8, 1, false⟩,
   ⟨4743, 4999, 512, 39, 7, 1, false⟩, ⟨4999, 5255, 512, 39, 6, 1, false⟩,
   ⟨5255, 5511, 512, 38, 6, 1, false⟩, ⟨5511, 5767, 512, 38, 6, 1, false⟩,
   ⟨5767, 6023, 512, 37, 5, 1, false⟩, ⟨6023, 6279, 512, 37, 6, 0, false⟩,
   ⟨6279, 6535, 512, 36, 6, 0, false⟩, ⟨6535, 7047, 512, 36, 7, 1, false⟩,
   ⟨7047, 7559, 512, 35, 10, 0, false⟩, ⟨7559, 8071, 512, 34, 6, 0, false⟩,
   ⟨8071, 8583, 512, 33, 6, 0, false⟩, ⟨8583, 9095, 512, 32, 5, 0, false⟩,
   ⟨9095, 9607, 512, 31, 5, 0, false⟩, ⟨9607, 10119, 512, 30, 4, 0, false⟩,
   ⟨10119, 10631, 512, 29, 4, 0, false⟩, ⟨10631, 11655, 512, 28, 7, 0, false⟩,
   ⟨11655, 12679, 512, 26, 6, 0, false⟩, ⟨12679, 13703, 512, 24, 5, 0, false⟩,
   ⟨13703, 14727, 512, 22, 5, 0, false⟩, ⟨14727, 15751, 512, 20, 5, 0, false⟩,
   ⟨15751, 16775, 512, 18, 4, 0, false⟩, ⟨16775, 17799, 512, 16, 4, 0, false⟩,
   ⟨17799, 19847, 512, 14, 7, 0, false⟩, ⟨19847, 21895, 512, 10, 6, 0, false⟩,
   ⟨21895, 23943, 512, 6, 5, 0, false⟩, ⟨23943, 24576, 512, 2, 2, 0, false⟩]
theorem pcp042_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 3 48 1 24576 512 2713 512 pcp042_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od3_s1_55 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od3_s1 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 3
        2713 512 24576 512) :=
  pcp042_oddSeg 3 2713 512 (by decide) 24576 512 (by decide)
    pcp042_od3_s1_boxes rfl pcp042_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
