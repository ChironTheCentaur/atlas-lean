/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od8_s0_0 :
    pcp015_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_1 :
    pcp015_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_2 :
    pcp015_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_3 :
    pcp015_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_4 :
    pcp015_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_5 :
    pcp015_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_6 :
    pcp015_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_7 :
    pcp015_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_8 :
    pcp015_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_9 :
    pcp015_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_10 :
    pcp015_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_11 :
    pcp015_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_12 :
    pcp015_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_13 :
    pcp015_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_14 :
    pcp015_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_15 :
    pcp015_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_16 :
    pcp015_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_17 :
    pcp015_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_18 :
    pcp015_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_19 :
    pcp015_odBoxOk 8
      ⟨647, 648, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_20 :
    pcp015_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_21 :
    pcp015_odBoxOk 8
      ⟨1297, 1298, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_22 :
    pcp015_odBoxOk 8
      ⟨1298, 1299, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_23 :
    pcp015_odBoxOk 8
      ⟨2598, 2599, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_24 :
    pcp015_odBoxOk 8
      ⟨5198, 5199, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s0_25 :
    pcp015_odBoxOk 8
      ⟨5199, 5200, 512, 44, 16, 1, false⟩ = true := by
  decide +kernel
def pcp015_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 10, 1, false⟩, ⟨321, 322, 32, 38, 11, 1, false⟩,
   ⟨644, 645, 64, 38, 10, 1, false⟩, ⟨645, 646, 64, 38, 11, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 12, 1, false⟩,
   ⟨1296, 1297, 128, 38, 12, 1, false⟩, ⟨1297, 1298, 128, 38, 12, 1, false⟩,
   ⟨1298, 1299, 128, 38, 13, 1, false⟩, ⟨2598, 2599, 256, 44, 13, 1, false⟩,
   ⟨5198, 5199, 512, 44, 14, 1, false⟩, ⟨5199, 5200, 512, 44, 16, 1, false⟩]
theorem pcp015_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 8 48 1 5200 512 72 8 pcp015_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od8_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 8
        72 8 5200 512) :=
  pcp015_oddSeg 8 72 8 (by decide) 5200 512 (by decide)
    pcp015_od8_s0_boxes rfl pcp015_od8_s0_ok

theorem pcp015_od8_s1_0 :
    pcp015_odBoxOk 8
      ⟨2608, 2609, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_1 :
    pcp015_odBoxOk 8
      ⟨2609, 2611, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_2 :
    pcp015_odBoxOk 8
      ⟨2611, 2613, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_3 :
    pcp015_odBoxOk 8
      ⟨2613, 2617, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_4 :
    pcp015_odBoxOk 8
      ⟨2617, 2621, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_5 :
    pcp015_odBoxOk 8
      ⟨2621, 2625, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_6 :
    pcp015_odBoxOk 8
      ⟨2625, 2629, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_7 :
    pcp015_odBoxOk 8
      ⟨2629, 2637, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_8 :
    pcp015_odBoxOk 8
      ⟨2637, 2645, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_9 :
    pcp015_odBoxOk 8
      ⟨2645, 2653, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_10 :
    pcp015_odBoxOk 8
      ⟨2653, 2661, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_11 :
    pcp015_odBoxOk 8
      ⟨2661, 2669, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_12 :
    pcp015_odBoxOk 8
      ⟨2669, 2677, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_13 :
    pcp015_odBoxOk 8
      ⟨2677, 2693, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_14 :
    pcp015_odBoxOk 8
      ⟨2693, 2709, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_15 :
    pcp015_odBoxOk 8
      ⟨2709, 2725, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_16 :
    pcp015_odBoxOk 8
      ⟨2725, 2741, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_17 :
    pcp015_odBoxOk 8
      ⟨2741, 2757, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_18 :
    pcp015_odBoxOk 8
      ⟨2757, 2773, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_19 :
    pcp015_odBoxOk 8
      ⟨2773, 2789, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_20 :
    pcp015_odBoxOk 8
      ⟨2789, 2805, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_21 :
    pcp015_odBoxOk 8
      ⟨2805, 2821, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_22 :
    pcp015_odBoxOk 8
      ⟨2821, 2837, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_23 :
    pcp015_odBoxOk 8
      ⟨2837, 2869, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_24 :
    pcp015_odBoxOk 8
      ⟨2869, 2901, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_25 :
    pcp015_odBoxOk 8
      ⟨2901, 2933, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_26 :
    pcp015_odBoxOk 8
      ⟨2933, 2965, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_27 :
    pcp015_odBoxOk 8
      ⟨2965, 2997, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_28 :
    pcp015_odBoxOk 8
      ⟨2997, 3029, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_29 :
    pcp015_odBoxOk 8
      ⟨3029, 3061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_30 :
    pcp015_odBoxOk 8
      ⟨3061, 3093, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_31 :
    pcp015_odBoxOk 8
      ⟨3093, 3125, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_32 :
    pcp015_odBoxOk 8
      ⟨3125, 3157, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_33 :
    pcp015_odBoxOk 8
      ⟨3157, 3189, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_34 :
    pcp015_odBoxOk 8
      ⟨3189, 3221, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_35 :
    pcp015_odBoxOk 8
      ⟨3221, 3253, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_36 :
    pcp015_odBoxOk 8
      ⟨3253, 3285, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_37 :
    pcp015_odBoxOk 8
      ⟨3285, 3317, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_38 :
    pcp015_odBoxOk 8
      ⟨3317, 3349, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_39 :
    pcp015_odBoxOk 8
      ⟨3349, 3381, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_40 :
    pcp015_odBoxOk 8
      ⟨3381, 3445, 256, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_41 :
    pcp015_odBoxOk 8
      ⟨3445, 3509, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_42 :
    pcp015_odBoxOk 8
      ⟨3509, 3573, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_43 :
    pcp015_odBoxOk 8
      ⟨3573, 3637, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_44 :
    pcp015_odBoxOk 8
      ⟨3637, 3701, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_45 :
    pcp015_odBoxOk 8
      ⟨3701, 3765, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_46 :
    pcp015_odBoxOk 8
      ⟨3765, 3829, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_47 :
    pcp015_odBoxOk 8
      ⟨3829, 3893, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_48 :
    pcp015_odBoxOk 8
      ⟨3893, 3957, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_49 :
    pcp015_odBoxOk 8
      ⟨3957, 4021, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_50 :
    pcp015_odBoxOk 8
      ⟨4021, 4085, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_51 :
    pcp015_odBoxOk 8
      ⟨4085, 4149, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_52 :
    pcp015_odBoxOk 8
      ⟨4149, 4213, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_53 :
    pcp015_odBoxOk 8
      ⟨4213, 4341, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_54 :
    pcp015_odBoxOk 8
      ⟨4341, 4469, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_55 :
    pcp015_odBoxOk 8
      ⟨4469, 4597, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_56 :
    pcp015_odBoxOk 8
      ⟨4597, 4725, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_57 :
    pcp015_odBoxOk 8
      ⟨4725, 4853, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_58 :
    pcp015_odBoxOk 8
      ⟨4853, 4981, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_59 :
    pcp015_odBoxOk 8
      ⟨4981, 5109, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_60 :
    pcp015_odBoxOk 8
      ⟨5109, 5237, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_61 :
    pcp015_odBoxOk 8
      ⟨5237, 5365, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_62 :
    pcp015_odBoxOk 8
      ⟨5365, 5493, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_63 :
    pcp015_odBoxOk 8
      ⟨5493, 5621, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_64 :
    pcp015_odBoxOk 8
      ⟨5621, 5749, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_65 :
    pcp015_odBoxOk 8
      ⟨5749, 6005, 256, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_66 :
    pcp015_odBoxOk 8
      ⟨6005, 6261, 256, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_67 :
    pcp015_odBoxOk 8
      ⟨6261, 6517, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_68 :
    pcp015_odBoxOk 8
      ⟨6517, 6773, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_69 :
    pcp015_odBoxOk 8
      ⟨6773, 7029, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_70 :
    pcp015_odBoxOk 8
      ⟨7029, 7285, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_71 :
    pcp015_odBoxOk 8
      ⟨7285, 7541, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_72 :
    pcp015_odBoxOk 8
      ⟨7541, 7797, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_73 :
    pcp015_odBoxOk 8
      ⟨7797, 8053, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_74 :
    pcp015_odBoxOk 8
      ⟨8053, 8309, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_75 :
    pcp015_odBoxOk 8
      ⟨8309, 8565, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_76 :
    pcp015_odBoxOk 8
      ⟨8565, 8821, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_77 :
    pcp015_odBoxOk 8
      ⟨8821, 9077, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_78 :
    pcp015_odBoxOk 8
      ⟨9077, 9333, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_79 :
    pcp015_odBoxOk 8
      ⟨9333, 9845, 256, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_80 :
    pcp015_odBoxOk 8
      ⟨9845, 10357, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_81 :
    pcp015_odBoxOk 8
      ⟨10357, 10869, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_82 :
    pcp015_odBoxOk 8
      ⟨10869, 11381, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_83 :
    pcp015_odBoxOk 8
      ⟨22762, 23669, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od8_s1_84 :
    pcp015_odBoxOk 8
      ⟨23669, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨2608, 2609, 256, 44, 13, 1, false⟩, ⟨2609, 2611, 256, 38, 13, 1, false⟩,
   ⟨2611, 2613, 256, 38, 12, 1, false⟩, ⟨2613, 2617, 256, 38, 13, 1, false⟩,
   ⟨2617, 2621, 256, 38, 11, 1, false⟩, ⟨2621, 2625, 256, 38, 11, 1, false⟩,
   ⟨2625, 2629, 256, 38, 10, 1, false⟩, ⟨2629, 2637, 256, 38, 11, 1, false⟩,
   ⟨2637, 2645, 256, 38, 10, 1, false⟩, ⟨2645, 2653, 256, 38, 10, 1, false⟩,
   ⟨2653, 2661, 256, 38, 9, 1, false⟩, ⟨2661, 2669, 256, 38, 9, 1, false⟩,
   ⟨2669, 2677, 256, 38, 9, 1, false⟩, ⟨2677, 2693, 256, 38, 11, 1, false⟩,
   ⟨2693, 2709, 256, 38, 9, 1, false⟩, ⟨2709, 2725, 256, 38, 9, 1, false⟩,
   ⟨2725, 2741, 256, 38, 9, 1, false⟩, ⟨2741, 2757, 256, 38, 8, 1, false⟩,
   ⟨2757, 2773, 256, 38, 8, 1, false⟩, ⟨2773, 2789, 256, 38, 8, 1, false⟩,
   ⟨2789, 2805, 256, 38, 8, 1, false⟩, ⟨2805, 2821, 256, 38, 8, 1, false⟩,
   ⟨2821, 2837, 256, 37, 7, 1, false⟩, ⟨2837, 2869, 256, 37, 10, 1, false⟩,
   ⟨2869, 2901, 256, 37, 9, 1, false⟩, ⟨2901, 2933, 256, 37, 8, 1, false⟩,
   ⟨2933, 2965, 256, 37, 8, 1, false⟩, ⟨2965, 2997, 256, 37, 8, 1, false⟩,
   ⟨2997, 3029, 256, 37, 7, 1, false⟩, ⟨3029, 3061, 256, 37, 7, 1, false⟩,
   ⟨3061, 3093, 256, 37, 7, 1, false⟩, ⟨3093, 3125, 256, 36, 7, 1, false⟩,
   ⟨3125, 3157, 256, 36, 7, 1, false⟩, ⟨3157, 3189, 256, 36, 7, 1, false⟩,
   ⟨3189, 3221, 256, 36, 7, 1, false⟩, ⟨3221, 3253, 256, 36, 7, 1, false⟩,
   ⟨3253, 3285, 256, 36, 7, 1, false⟩, ⟨3285, 3317, 256, 36, 6, 1, false⟩,
   ⟨3317, 3349, 256, 36, 6, 1, false⟩, ⟨3349, 3381, 256, 35, 6, 1, false⟩,
   ⟨3381, 3445, 256, 35, 9, 1, false⟩, ⟨3445, 3509, 256, 35, 8, 1, false⟩,
   ⟨3509, 3573, 256, 35, 7, 1, false⟩, ⟨3573, 3637, 256, 35, 7, 1, false⟩,
   ⟨3637, 3701, 256, 34, 7, 1, false⟩, ⟨3701, 3765, 256, 34, 6, 1, false⟩,
   ⟨3765, 3829, 256, 34, 6, 1, false⟩, ⟨3829, 3893, 256, 34, 6, 1, false⟩,
   ⟨3893, 3957, 256, 33, 6, 1, false⟩, ⟨3957, 4021, 256, 33, 5, 1, false⟩,
   ⟨4021, 4085, 256, 33, 5, 1, false⟩, ⟨4085, 4149, 256, 33, 5, 1, false⟩,
   ⟨4149, 4213, 256, 32, 5, 1, false⟩, ⟨4213, 4341, 256, 32, 7, 1, false⟩,
   ⟨4341, 4469, 256, 32, 7, 1, false⟩, ⟨4469, 4597, 256, 31, 6, 1, false⟩,
   ⟨4597, 4725, 256, 31, 6, 1, false⟩, ⟨4725, 4853, 256, 30, 5, 1, false⟩,
   ⟨4853, 4981, 256, 30, 5, 1, false⟩, ⟨4981, 5109, 256, 29, 5, 1, false⟩]
def pcp015_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨5109, 5237, 256, 29, 6, 0, false⟩, ⟨5237, 5365, 256, 28, 5, 0, false⟩,
   ⟨5365, 5493, 256, 28, 5, 0, false⟩, ⟨5493, 5621, 256, 27, 5, 0, false⟩,
   ⟨5621, 5749, 256, 27, 5, 0, false⟩, ⟨5749, 6005, 256, 26, 7, 1, false⟩,
   ⟨6005, 6261, 256, 25, 6, 1, false⟩, ⟨6261, 6517, 256, 24, 6, 0, false⟩,
   ⟨6517, 6773, 256, 23, 5, 0, false⟩, ⟨6773, 7029, 256, 22, 5, 0, false⟩,
   ⟨7029, 7285, 256, 21, 5, 0, false⟩, ⟨7285, 7541, 256, 20, 5, 0, false⟩,
   ⟨7541, 7797, 256, 19, 5, 0, false⟩, ⟨7797, 8053, 256, 18, 5, 0, false⟩,
   ⟨8053, 8309, 256, 17, 5, 0, false⟩, ⟨8309, 8565, 256, 16, 4, 0, false⟩,
   ⟨8565, 8821, 256, 15, 4, 0, false⟩, ⟨8821, 9077, 256, 14, 4, 0, false⟩,
   ⟨9077, 9333, 256, 13, 4, 0, false⟩, ⟨9333, 9845, 256, 12, 8, 0, false⟩,
   ⟨9845, 10357, 256, 10, 6, 0, false⟩, ⟨10357, 10869, 256, 8, 5, 0, false⟩,
   ⟨10869, 11381, 256, 6, 5, 0, false⟩, ⟨22762, 23669, 512, 4, 4, 0, false⟩,
   ⟨23669, 24576, 512, 2, 2, 0, false⟩]
def pcp015_od8_s1_boxes : List OddFastBox :=
  pcp015_od8_s1_boxes_c0 ++ pcp015_od8_s1_boxes_c1
private theorem pcp015_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 8 48 1 24576 512
      5109 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 8 48 1 24576 512
      2608 256 (pcp015_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_59 <|
  hr
private theorem pcp015_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 8 48 1 24576 512
      5109 256 pcp015_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od8_s1_84 <|
  checkOddSegFast_nil (by decide)
theorem pcp015_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 8 48 1 24576 512
      2608 256 pcp015_od8_s1_boxes = true :=
  pcp015_od8_s1_ok_s0 <|
  pcp015_od8_s1_ok_last

theorem pcp015_od8_s1 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 8
        2608 256 24576 512) :=
  pcp015_oddSeg 8 2608 256 (by decide) 24576 512 (by decide)
    pcp015_od8_s1_boxes rfl pcp015_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
