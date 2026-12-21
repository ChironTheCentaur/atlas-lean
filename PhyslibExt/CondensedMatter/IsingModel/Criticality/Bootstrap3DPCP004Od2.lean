/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP004Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[121/100,61/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp004_od2_s0_0 :
    pcp004_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_1 :
    pcp004_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_2 :
    pcp004_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_3 :
    pcp004_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_4 :
    pcp004_odBoxOk 2
      ⟨206, 207, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_5 :
    pcp004_odBoxOk 2
      ⟨414, 415, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_6 :
    pcp004_odBoxOk 2
      ⟨830, 831, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_7 :
    pcp004_odBoxOk 2
      ⟨1662, 1663, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp004_od2_s0_8 :
    pcp004_odBoxOk 2
      ⟨3326, 3327, 1024, 51, 17, 5, true⟩ = true := by
  decide +kernel
def pcp004_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 13, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 14, 1, true⟩,
   ⟨414, 415, 128, 45, 13, 4, true⟩, ⟨830, 831, 256, 51, 14, 4, true⟩,
   ⟨1662, 1663, 512, 51, 15, 4, true⟩, ⟨3326, 3327, 1024, 51, 17, 5, true⟩]
theorem pcp004_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 2 48 1 3327 1024 48 16 pcp004_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp004_od2_s0 :
    OnRect 1027 1030 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp004_alpha 48 1 2
        48 16 3327 1024) :=
  pcp004_oddSeg 2 48 16 (by decide) 3327 1024 (by decide)
    pcp004_od2_s0_boxes rfl pcp004_od2_s0_ok

theorem pcp004_od2_s1_0 :
    pcp004_odBoxOk 2
      ⟨4719, 4721, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_1 :
    pcp004_odBoxOk 2
      ⟨4721, 4725, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_2 :
    pcp004_odBoxOk 2
      ⟨4725, 4733, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_3 :
    pcp004_odBoxOk 2
      ⟨4733, 4749, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_4 :
    pcp004_odBoxOk 2
      ⟨4749, 4781, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_5 :
    pcp004_odBoxOk 2
      ⟨4781, 4813, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_6 :
    pcp004_odBoxOk 2
      ⟨4813, 4845, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_7 :
    pcp004_odBoxOk 2
      ⟨4845, 4877, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_8 :
    pcp004_odBoxOk 2
      ⟨4877, 4941, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_9 :
    pcp004_odBoxOk 2
      ⟨4941, 5005, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_10 :
    pcp004_odBoxOk 2
      ⟨5005, 5069, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_11 :
    pcp004_odBoxOk 2
      ⟨5069, 5133, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_12 :
    pcp004_odBoxOk 2
      ⟨5133, 5197, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_13 :
    pcp004_odBoxOk 2
      ⟨5197, 5261, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_14 :
    pcp004_odBoxOk 2
      ⟨5261, 5325, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_15 :
    pcp004_odBoxOk 2
      ⟨5325, 5453, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_16 :
    pcp004_odBoxOk 2
      ⟨5453, 5581, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_17 :
    pcp004_odBoxOk 2
      ⟨5581, 5709, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_18 :
    pcp004_odBoxOk 2
      ⟨5709, 5837, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_19 :
    pcp004_odBoxOk 2
      ⟨5837, 5965, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_20 :
    pcp004_odBoxOk 2
      ⟨5965, 6093, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_21 :
    pcp004_odBoxOk 2
      ⟨6093, 6221, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_22 :
    pcp004_odBoxOk 2
      ⟨6221, 6349, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_23 :
    pcp004_odBoxOk 2
      ⟨6349, 6477, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_24 :
    pcp004_odBoxOk 2
      ⟨6477, 6733, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_25 :
    pcp004_odBoxOk 2
      ⟨6733, 6989, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_26 :
    pcp004_odBoxOk 2
      ⟨6989, 7245, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_27 :
    pcp004_odBoxOk 2
      ⟨7245, 7501, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_28 :
    pcp004_odBoxOk 2
      ⟨7501, 7757, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_29 :
    pcp004_odBoxOk 2
      ⟨7757, 8013, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_30 :
    pcp004_odBoxOk 2
      ⟨8013, 8269, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_31 :
    pcp004_odBoxOk 2
      ⟨8269, 8525, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_32 :
    pcp004_odBoxOk 2
      ⟨8525, 8781, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_33 :
    pcp004_odBoxOk 2
      ⟨8781, 9037, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_34 :
    pcp004_odBoxOk 2
      ⟨9037, 9293, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_35 :
    pcp004_odBoxOk 2
      ⟨9293, 9549, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_36 :
    pcp004_odBoxOk 2
      ⟨9549, 9805, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_37 :
    pcp004_odBoxOk 2
      ⟨9805, 10317, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_38 :
    pcp004_odBoxOk 2
      ⟨10317, 10829, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_39 :
    pcp004_odBoxOk 2
      ⟨10829, 11341, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_40 :
    pcp004_odBoxOk 2
      ⟨11341, 11853, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_41 :
    pcp004_odBoxOk 2
      ⟨11853, 12365, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_42 :
    pcp004_odBoxOk 2
      ⟨12365, 12877, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_43 :
    pcp004_odBoxOk 2
      ⟨12877, 13389, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_44 :
    pcp004_odBoxOk 2
      ⟨13389, 13901, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_45 :
    pcp004_odBoxOk 2
      ⟨13901, 14413, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_46 :
    pcp004_odBoxOk 2
      ⟨14413, 14925, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_47 :
    pcp004_odBoxOk 2
      ⟨14925, 15437, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_48 :
    pcp004_odBoxOk 2
      ⟨15437, 15949, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_49 :
    pcp004_odBoxOk 2
      ⟨15949, 16461, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_50 :
    pcp004_odBoxOk 2
      ⟨16461, 17485, 1024, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_51 :
    pcp004_odBoxOk 2
      ⟨17485, 18509, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_52 :
    pcp004_odBoxOk 2
      ⟨18509, 19533, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_53 :
    pcp004_odBoxOk 2
      ⟨19533, 20557, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_54 :
    pcp004_odBoxOk 2
      ⟨20557, 21581, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_55 :
    pcp004_odBoxOk 2
      ⟨21581, 22605, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_56 :
    pcp004_odBoxOk 2
      ⟨22605, 23629, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_57 :
    pcp004_odBoxOk 2
      ⟨23629, 24653, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_58 :
    pcp004_odBoxOk 2
      ⟨24653, 25677, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_59 :
    pcp004_odBoxOk 2
      ⟨25677, 26701, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_60 :
    pcp004_odBoxOk 2
      ⟨26701, 27725, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_61 :
    pcp004_odBoxOk 2
      ⟨27725, 29773, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_62 :
    pcp004_odBoxOk 2
      ⟨29773, 31821, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_63 :
    pcp004_odBoxOk 2
      ⟨31821, 33869, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_64 :
    pcp004_odBoxOk 2
      ⟨33869, 35917, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_65 :
    pcp004_odBoxOk 2
      ⟨35917, 37965, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_66 :
    pcp004_odBoxOk 2
      ⟨37965, 40013, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_67 :
    pcp004_odBoxOk 2
      ⟨40013, 42061, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_68 :
    pcp004_odBoxOk 2
      ⟨42061, 44109, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_69 :
    pcp004_odBoxOk 2
      ⟨44109, 46157, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp004_od2_s1_70 :
    pcp004_odBoxOk 2
      ⟨46157, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp004_od2_s1_boxes : List OddFastBox :=
  [⟨4719, 4721, 1024, 50, 13, 1, false⟩, ⟨4721, 4725, 1024, 50, 13, 1, false⟩,
   ⟨4725, 4733, 1024, 44, 13, 1, false⟩, ⟨4733, 4749, 1024, 44, 13, 1, false⟩,
   ⟨4749, 4781, 1024, 44, 13, 1, false⟩, ⟨4781, 4813, 1024, 44, 12, 1, false⟩,
   ⟨4813, 4845, 1024, 44, 11, 1, false⟩, ⟨4845, 4877, 1024, 44, 11, 1, false⟩,
   ⟨4877, 4941, 1024, 44, 13, 1, false⟩, ⟨4941, 5005, 1024, 44, 11, 1, false⟩,
   ⟨5005, 5069, 1024, 44, 11, 1, false⟩, ⟨5069, 5133, 1024, 44, 10, 1, false⟩,
   ⟨5133, 5197, 1024, 43, 10, 1, false⟩, ⟨5197, 5261, 1024, 43, 9, 1, false⟩,
   ⟨5261, 5325, 1024, 43, 9, 1, false⟩, ⟨5325, 5453, 1024, 43, 11, 1, false⟩,
   ⟨5453, 5581, 1024, 43, 10, 1, false⟩, ⟨5581, 5709, 1024, 43, 9, 1, false⟩,
   ⟨5709, 5837, 1024, 43, 9, 1, false⟩, ⟨5837, 5965, 1024, 43, 8, 1, false⟩,
   ⟨5965, 6093, 1024, 43, 8, 1, false⟩, ⟨6093, 6221, 1024, 43, 8, 1, false⟩,
   ⟨6221, 6349, 1024, 42, 7, 1, false⟩, ⟨6349, 6477, 1024, 42, 7, 1, false⟩,
   ⟨6477, 6733, 1024, 42, 10, 1, false⟩, ⟨6733, 6989, 1024, 42, 8, 1, false⟩,
   ⟨6989, 7245, 1024, 42, 8, 1, false⟩, ⟨7245, 7501, 1024, 41, 7, 1, false⟩,
   ⟨7501, 7757, 1024, 41, 7, 1, false⟩, ⟨7757, 8013, 1024, 41, 7, 1, false⟩,
   ⟨8013, 8269, 1024, 41, 7, 1, false⟩, ⟨8269, 8525, 1024, 40, 6, 1, false⟩,
   ⟨8525, 8781, 1024, 40, 6, 1, false⟩, ⟨8781, 9037, 1024, 40, 6, 1, false⟩,
   ⟨9037, 9293, 1024, 40, 5, 1, false⟩, ⟨9293, 9549, 1024, 39, 5, 1, false⟩,
   ⟨9549, 9805, 1024, 39, 5, 1, false⟩, ⟨9805, 10317, 1024, 39, 9, 1, false⟩,
   ⟨10317, 10829, 1024, 38, 7, 1, false⟩, ⟨10829, 11341, 1024, 38, 7, 1, false⟩,
   ⟨11341, 11853, 1024, 37, 6, 1, false⟩, ⟨11853, 12365, 1024, 37, 6, 1, false⟩,
   ⟨12365, 12877, 1024, 36, 5, 1, false⟩, ⟨12877, 13389, 1024, 36, 5, 1, false⟩,
   ⟨13389, 13901, 1024, 35, 5, 1, false⟩, ⟨13901, 14413, 1024, 35, 5, 1, false⟩,
   ⟨14413, 14925, 1024, 34, 5, 1, false⟩, ⟨14925, 15437, 1024, 34, 5, 1, false⟩,
   ⟨15437, 15949, 1024, 33, 5, 1, false⟩, ⟨15949, 16461, 1024, 33, 4, 1, false⟩,
   ⟨16461, 17485, 1024, 32, 8, 1, false⟩, ⟨17485, 18509, 1024, 31, 6, 1, false⟩,
   ⟨18509, 19533, 1024, 30, 5, 1, false⟩, ⟨19533, 20557, 1024, 29, 5, 1, false⟩,
   ⟨20557, 21581, 1024, 28, 6, 0, false⟩, ⟨21581, 22605, 1024, 27, 5, 0, false⟩,
   ⟨22605, 23629, 1024, 26, 5, 0, false⟩, ⟨23629, 24653, 1024, 25, 5, 0, false⟩,
   ⟨24653, 25677, 1024, 24, 4, 0, false⟩, ⟨25677, 26701, 1024, 23, 4, 0, false⟩,
   ⟨26701, 27725, 1024, 22, 4, 0, false⟩, ⟨27725, 29773, 1024, 21, 7, 1, false⟩,
   ⟨29773, 31821, 1024, 19, 6, 0, false⟩, ⟨31821, 33869, 1024, 17, 5, 0, false⟩,
   ⟨33869, 35917, 1024, 15, 5, 0, false⟩, ⟨35917, 37965, 1024, 13, 5, 0, false⟩,
   ⟨37965, 40013, 1024, 11, 5, 0, false⟩, ⟨40013, 42061, 1024, 9, 4, 0, false⟩,
   ⟨42061, 44109, 1024, 7, 4, 0, false⟩, ⟨44109, 46157, 1024, 5, 4, 0, false⟩,
   ⟨46157, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp004_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp004_pPos pcp004_pNeg pcp004_pPosCol pcp004_pNegCol
      1027 1030 2420 2440 2000 2 48 1 49152 1024 4719 1024 pcp004_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp004_od2_s1_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp004_od2_s1 :
    OnRect 1027 1030 2420 2440 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp004_alpha 48 1 2
        4719 1024 49152 1024) :=
  pcp004_oddSeg 2 4719 1024 (by decide) 49152 1024 (by decide)
    pcp004_od2_s1_boxes rfl pcp004_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
