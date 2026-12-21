/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP056Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp056_od4_s0_0 :
    pcp056_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_1 :
    pcp056_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_2 :
    pcp056_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_3 :
    pcp056_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_4 :
    pcp056_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_5 :
    pcp056_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_6 :
    pcp056_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_7 :
    pcp056_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_8 :
    pcp056_odBoxOk 4
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_9 :
    pcp056_odBoxOk 4
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_10 :
    pcp056_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_11 :
    pcp056_odBoxOk 4
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_12 :
    pcp056_odBoxOk 4
      ⟨180, 181, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_13 :
    pcp056_odBoxOk 4
      ⟨362, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_14 :
    pcp056_odBoxOk 4
      ⟨363, 364, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_15 :
    pcp056_odBoxOk 4
      ⟨364, 365, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_16 :
    pcp056_odBoxOk 4
      ⟨730, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_17 :
    pcp056_odBoxOk 4
      ⟨731, 732, 128, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s0_18 :
    pcp056_odBoxOk 4
      ⟨2928, 2929, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp056_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 11, 1, false⟩,
   ⟨177, 178, 32, 43, 11, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 13, 1, false⟩,
   ⟨362, 363, 64, 43, 12, 1, false⟩, ⟨363, 364, 64, 43, 12, 1, false⟩,
   ⟨364, 365, 64, 43, 13, 1, false⟩, ⟨730, 731, 128, 43, 13, 1, false⟩,
   ⟨731, 732, 128, 43, 16, 2, false⟩, ⟨2928, 2929, 512, 49, 17, 2, false⟩]
theorem pcp056_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 4 48 1 2929 512 80 16 pcp056_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od4_s0 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 4
        80 16 2929 512) :=
  pcp056_oddSeg 4 80 16 (by decide) 2929 512 (by decide)
    pcp056_od4_s0_boxes rfl pcp056_od4_s0_ok

theorem pcp056_od4_s1_0 :
    pcp056_odBoxOk 4
      ⟨3033, 3035, 512, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_1 :
    pcp056_odBoxOk 4
      ⟨3035, 3039, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_2 :
    pcp056_odBoxOk 4
      ⟨3039, 3047, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_3 :
    pcp056_odBoxOk 4
      ⟨3047, 3063, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_4 :
    pcp056_odBoxOk 4
      ⟨3063, 3079, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_5 :
    pcp056_odBoxOk 4
      ⟨3079, 3095, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_6 :
    pcp056_odBoxOk 4
      ⟨3095, 3127, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_7 :
    pcp056_odBoxOk 4
      ⟨3127, 3159, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_8 :
    pcp056_odBoxOk 4
      ⟨3159, 3191, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_9 :
    pcp056_odBoxOk 4
      ⟨3191, 3223, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_10 :
    pcp056_odBoxOk 4
      ⟨3223, 3255, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_11 :
    pcp056_odBoxOk 4
      ⟨3255, 3287, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_12 :
    pcp056_odBoxOk 4
      ⟨3287, 3351, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_13 :
    pcp056_odBoxOk 4
      ⟨3351, 3415, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_14 :
    pcp056_odBoxOk 4
      ⟨3415, 3479, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_15 :
    pcp056_odBoxOk 4
      ⟨3479, 3543, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_16 :
    pcp056_odBoxOk 4
      ⟨3543, 3607, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_17 :
    pcp056_odBoxOk 4
      ⟨3607, 3671, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_18 :
    pcp056_odBoxOk 4
      ⟨3671, 3735, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_19 :
    pcp056_odBoxOk 4
      ⟨3735, 3863, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_20 :
    pcp056_odBoxOk 4
      ⟨3863, 3991, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_21 :
    pcp056_odBoxOk 4
      ⟨3991, 4119, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_22 :
    pcp056_odBoxOk 4
      ⟨4119, 4247, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_23 :
    pcp056_odBoxOk 4
      ⟨4247, 4375, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_24 :
    pcp056_odBoxOk 4
      ⟨4375, 4503, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_25 :
    pcp056_odBoxOk 4
      ⟨4503, 4631, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_26 :
    pcp056_odBoxOk 4
      ⟨4631, 4759, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_27 :
    pcp056_odBoxOk 4
      ⟨4759, 4887, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_28 :
    pcp056_odBoxOk 4
      ⟨4887, 5143, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_29 :
    pcp056_odBoxOk 4
      ⟨5143, 5399, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_30 :
    pcp056_odBoxOk 4
      ⟨5399, 5655, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_31 :
    pcp056_odBoxOk 4
      ⟨5655, 5911, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_32 :
    pcp056_odBoxOk 4
      ⟨5911, 6167, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_33 :
    pcp056_odBoxOk 4
      ⟨6167, 6423, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_34 :
    pcp056_odBoxOk 4
      ⟨6423, 6679, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_35 :
    pcp056_odBoxOk 4
      ⟨6679, 6935, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_36 :
    pcp056_odBoxOk 4
      ⟨6935, 7447, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_37 :
    pcp056_odBoxOk 4
      ⟨7447, 7959, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_38 :
    pcp056_odBoxOk 4
      ⟨7959, 8471, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_39 :
    pcp056_odBoxOk 4
      ⟨8471, 8983, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_40 :
    pcp056_odBoxOk 4
      ⟨8983, 9495, 512, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_41 :
    pcp056_odBoxOk 4
      ⟨9495, 10007, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_42 :
    pcp056_odBoxOk 4
      ⟨10007, 10519, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_43 :
    pcp056_odBoxOk 4
      ⟨10519, 11543, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_44 :
    pcp056_odBoxOk 4
      ⟨11543, 12567, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_45 :
    pcp056_odBoxOk 4
      ⟨12567, 13591, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_46 :
    pcp056_odBoxOk 4
      ⟨13591, 14615, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_47 :
    pcp056_odBoxOk 4
      ⟨14615, 15639, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_48 :
    pcp056_odBoxOk 4
      ⟨15639, 16663, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_49 :
    pcp056_odBoxOk 4
      ⟨16663, 17687, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_50 :
    pcp056_odBoxOk 4
      ⟨17687, 19735, 512, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_51 :
    pcp056_odBoxOk 4
      ⟨19735, 21783, 512, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_52 :
    pcp056_odBoxOk 4
      ⟨21783, 23831, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp056_od4_s1_53 :
    pcp056_odBoxOk 4
      ⟨23831, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp056_od4_s1_boxes : List OddFastBox :=
  [⟨3033, 3035, 512, 49, 13, 1, false⟩, ⟨3035, 3039, 512, 43, 13, 1, false⟩,
   ⟨3039, 3047, 512, 43, 13, 1, false⟩, ⟨3047, 3063, 512, 43, 13, 1, false⟩,
   ⟨3063, 3079, 512, 43, 11, 1, false⟩, ⟨3079, 3095, 512, 42, 11, 1, false⟩,
   ⟨3095, 3127, 512, 42, 13, 1, false⟩, ⟨3127, 3159, 512, 42, 11, 1, false⟩,
   ⟨3159, 3191, 512, 42, 10, 1, false⟩, ⟨3191, 3223, 512, 42, 9, 1, false⟩,
   ⟨3223, 3255, 512, 42, 9, 1, false⟩, ⟨3255, 3287, 512, 42, 9, 1, false⟩,
   ⟨3287, 3351, 512, 42, 10, 1, false⟩, ⟨3351, 3415, 512, 42, 9, 1, false⟩,
   ⟨3415, 3479, 512, 42, 9, 1, false⟩, ⟨3479, 3543, 512, 42, 8, 1, false⟩,
   ⟨3543, 3607, 512, 42, 8, 1, false⟩, ⟨3607, 3671, 512, 41, 7, 1, false⟩,
   ⟨3671, 3735, 512, 41, 7, 1, false⟩, ⟨3735, 3863, 512, 41, 9, 1, false⟩,
   ⟨3863, 3991, 512, 41, 8, 1, false⟩, ⟨3991, 4119, 512, 41, 7, 1, false⟩,
   ⟨4119, 4247, 512, 40, 7, 1, false⟩, ⟨4247, 4375, 512, 40, 7, 1, false⟩,
   ⟨4375, 4503, 512, 40, 7, 1, false⟩, ⟨4503, 4631, 512, 40, 6, 1, false⟩,
   ⟨4631, 4759, 512, 39, 6, 1, false⟩, ⟨4759, 4887, 512, 39, 6, 1, false⟩,
   ⟨4887, 5143, 512, 39, 8, 1, false⟩, ⟨5143, 5399, 512, 38, 7, 1, false⟩,
   ⟨5399, 5655, 512, 38, 6, 1, false⟩, ⟨5655, 5911, 512, 37, 6, 1, false⟩,
   ⟨5911, 6167, 512, 37, 6, 1, false⟩, ⟨6167, 6423, 512, 36, 5, 1, false⟩,
   ⟨6423, 6679, 512, 36, 5, 1, false⟩, ⟨6679, 6935, 512, 35, 5, 1, false⟩,
   ⟨6935, 7447, 512, 35, 7, 1, false⟩, ⟨7447, 7959, 512, 34, 6, 1, false⟩,
   ⟨7959, 8471, 512, 33, 6, 1, false⟩, ⟨8471, 8983, 512, 32, 5, 1, false⟩,
   ⟨8983, 9495, 512, 31, 7, 0, false⟩, ⟨9495, 10007, 512, 30, 6, 0, false⟩,
   ⟨10007, 10519, 512, 29, 5, 0, false⟩, ⟨10519, 11543, 512, 28, 7, 1, false⟩,
   ⟨11543, 12567, 512, 26, 6, 0, false⟩, ⟨12567, 13591, 512, 24, 6, 0, false⟩,
   ⟨13591, 14615, 512, 22, 5, 0, false⟩, ⟨14615, 15639, 512, 20, 5, 0, false⟩,
   ⟨15639, 16663, 512, 18, 5, 0, false⟩, ⟨16663, 17687, 512, 16, 4, 0, false⟩,
   ⟨17687, 19735, 512, 14, 7, 0, false⟩, ⟨19735, 21783, 512, 10, 6, 0, false⟩,
   ⟨21783, 23831, 512, 6, 5, 0, false⟩, ⟨23831, 24576, 512, 2, 2, 0, false⟩]
theorem pcp056_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp056_pPos pcp056_pNeg pcp056_pPosCol pcp056_pNegCol
      515 517 1220 1230 1000 4 48 1 24576 512 3033 512 pcp056_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp056_od4_s1_53 <|
  checkOddSegFast_nil (by decide)

theorem pcp056_od4_s1 :
    OnRect 515 517 1220 1230 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp056_alpha 48 1 4
        3033 512 24576 512) :=
  pcp056_oddSeg 4 3033 512 (by decide) 24576 512 (by decide)
    pcp056_od4_s1_boxes rfl pcp056_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
