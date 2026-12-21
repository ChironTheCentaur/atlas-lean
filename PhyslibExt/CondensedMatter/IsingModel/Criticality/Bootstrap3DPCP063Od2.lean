/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP063Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[6/5,121/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp063_od2_s0_0 :
    pcp063_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od2_s0_1 :
    pcp063_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od2_s0_2 :
    pcp063_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp063_od2_s0_3 :
    pcp063_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od2_s0_4 :
    pcp063_odBoxOk 2
      ⟨206, 207, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od2_s0_5 :
    pcp063_odBoxOk 2
      ⟨414, 415, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp063_od2_s0_6 :
    pcp063_odBoxOk 2
      ⟨830, 831, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp063_od2_s0_7 :
    pcp063_odBoxOk 2
      ⟨1662, 1663, 512, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp063_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 13, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 14, 1, true⟩,
   ⟨414, 415, 128, 45, 13, 4, true⟩, ⟨830, 831, 256, 51, 14, 4, true⟩,
   ⟨1662, 1663, 512, 51, 17, 4, true⟩]
theorem pcp063_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 2 48 1 1663 512 48 16 pcp063_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp063_od2_s0 :
    OnRect 1027 1030 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp063_alpha 48 1 2
        48 16 1663 512) :=
  pcp063_oddSeg 2 48 16 (by decide) 1663 512 (by decide)
    pcp063_od2_s0_boxes rfl pcp063_od2_s0_ok

theorem pcp063_od2_s1_0 :
    pcp063_odBoxOk 2
      ⟨2327, 2329, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_1 :
    pcp063_odBoxOk 2
      ⟨2329, 2333, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_2 :
    pcp063_odBoxOk 2
      ⟨2333, 2341, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_3 :
    pcp063_odBoxOk 2
      ⟨2341, 2357, 512, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_4 :
    pcp063_odBoxOk 2
      ⟨2357, 2373, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_5 :
    pcp063_odBoxOk 2
      ⟨2373, 2389, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_6 :
    pcp063_odBoxOk 2
      ⟨2389, 2405, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_7 :
    pcp063_odBoxOk 2
      ⟨2405, 2421, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_8 :
    pcp063_odBoxOk 2
      ⟨2421, 2453, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_9 :
    pcp063_odBoxOk 2
      ⟨2453, 2485, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_10 :
    pcp063_odBoxOk 2
      ⟨2485, 2517, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_11 :
    pcp063_odBoxOk 2
      ⟨2517, 2549, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_12 :
    pcp063_odBoxOk 2
      ⟨2549, 2581, 512, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_13 :
    pcp063_odBoxOk 2
      ⟨2581, 2613, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_14 :
    pcp063_odBoxOk 2
      ⟨2613, 2645, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_15 :
    pcp063_odBoxOk 2
      ⟨2645, 2709, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_16 :
    pcp063_odBoxOk 2
      ⟨2709, 2773, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_17 :
    pcp063_odBoxOk 2
      ⟨2773, 2837, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_18 :
    pcp063_odBoxOk 2
      ⟨2837, 2901, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_19 :
    pcp063_odBoxOk 2
      ⟨2901, 2965, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_20 :
    pcp063_odBoxOk 2
      ⟨2965, 3029, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_21 :
    pcp063_odBoxOk 2
      ⟨3029, 3093, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_22 :
    pcp063_odBoxOk 2
      ⟨3093, 3157, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_23 :
    pcp063_odBoxOk 2
      ⟨3157, 3221, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_24 :
    pcp063_odBoxOk 2
      ⟨3221, 3349, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_25 :
    pcp063_odBoxOk 2
      ⟨3349, 3477, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_26 :
    pcp063_odBoxOk 2
      ⟨3477, 3605, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_27 :
    pcp063_odBoxOk 2
      ⟨3605, 3733, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_28 :
    pcp063_odBoxOk 2
      ⟨3733, 3861, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_29 :
    pcp063_odBoxOk 2
      ⟨3861, 3989, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_30 :
    pcp063_odBoxOk 2
      ⟨3989, 4117, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_31 :
    pcp063_odBoxOk 2
      ⟨4117, 4245, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_32 :
    pcp063_odBoxOk 2
      ⟨4245, 4373, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_33 :
    pcp063_odBoxOk 2
      ⟨4373, 4501, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_34 :
    pcp063_odBoxOk 2
      ⟨4501, 4629, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_35 :
    pcp063_odBoxOk 2
      ⟨4629, 4757, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_36 :
    pcp063_odBoxOk 2
      ⟨4757, 4885, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_37 :
    pcp063_odBoxOk 2
      ⟨4885, 5141, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_38 :
    pcp063_odBoxOk 2
      ⟨5141, 5397, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_39 :
    pcp063_odBoxOk 2
      ⟨5397, 5653, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_40 :
    pcp063_odBoxOk 2
      ⟨5653, 5909, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_41 :
    pcp063_odBoxOk 2
      ⟨5909, 6165, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_42 :
    pcp063_odBoxOk 2
      ⟨6165, 6421, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_43 :
    pcp063_odBoxOk 2
      ⟨6421, 6677, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_44 :
    pcp063_odBoxOk 2
      ⟨6677, 6933, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_45 :
    pcp063_odBoxOk 2
      ⟨6933, 7189, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_46 :
    pcp063_odBoxOk 2
      ⟨7189, 7445, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_47 :
    pcp063_odBoxOk 2
      ⟨7445, 7701, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_48 :
    pcp063_odBoxOk 2
      ⟨7701, 7957, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_49 :
    pcp063_odBoxOk 2
      ⟨7957, 8213, 512, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_50 :
    pcp063_odBoxOk 2
      ⟨8213, 8725, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_51 :
    pcp063_odBoxOk 2
      ⟨8725, 9237, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_52 :
    pcp063_odBoxOk 2
      ⟨9237, 9749, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_53 :
    pcp063_odBoxOk 2
      ⟨9749, 10261, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_54 :
    pcp063_odBoxOk 2
      ⟨10261, 10773, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_55 :
    pcp063_odBoxOk 2
      ⟨10773, 11285, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_56 :
    pcp063_odBoxOk 2
      ⟨11285, 11797, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_57 :
    pcp063_odBoxOk 2
      ⟨11797, 12309, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_58 :
    pcp063_odBoxOk 2
      ⟨12309, 12821, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_59 :
    pcp063_odBoxOk 2
      ⟨12821, 13333, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_60 :
    pcp063_odBoxOk 2
      ⟨13333, 13845, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_61 :
    pcp063_odBoxOk 2
      ⟨13845, 14869, 512, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_62 :
    pcp063_odBoxOk 2
      ⟨14869, 15893, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_63 :
    pcp063_odBoxOk 2
      ⟨15893, 16917, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_64 :
    pcp063_odBoxOk 2
      ⟨16917, 17941, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_65 :
    pcp063_odBoxOk 2
      ⟨17941, 18965, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_66 :
    pcp063_odBoxOk 2
      ⟨18965, 19989, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_67 :
    pcp063_odBoxOk 2
      ⟨19989, 21013, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_68 :
    pcp063_odBoxOk 2
      ⟨21013, 22037, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_69 :
    pcp063_odBoxOk 2
      ⟨22037, 23061, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od2_s1_70 :
    pcp063_odBoxOk 2
      ⟨23061, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp063_od2_s1_boxes : List OddFastBox :=
  [⟨2327, 2329, 512, 50, 13, 1, false⟩, ⟨2329, 2333, 512, 44, 13, 1, false⟩,
   ⟨2333, 2341, 512, 44, 13, 1, false⟩, ⟨2341, 2357, 512, 44, 15, 1, false⟩,
   ⟨2357, 2373, 512, 44, 13, 1, false⟩, ⟨2373, 2389, 512, 44, 12, 1, false⟩,
   ⟨2389, 2405, 512, 44, 11, 1, false⟩, ⟨2405, 2421, 512, 44, 11, 1, false⟩,
   ⟨2421, 2453, 512, 44, 13, 1, false⟩, ⟨2453, 2485, 512, 44, 11, 1, false⟩,
   ⟨2485, 2517, 512, 44, 11, 1, false⟩, ⟨2517, 2549, 512, 44, 10, 1, false⟩,
   ⟨2549, 2581, 512, 44, 10, 1, false⟩, ⟨2581, 2613, 512, 43, 9, 1, false⟩,
   ⟨2613, 2645, 512, 43, 9, 1, false⟩, ⟨2645, 2709, 512, 43, 11, 1, false⟩,
   ⟨2709, 2773, 512, 43, 10, 1, false⟩, ⟨2773, 2837, 512, 43, 9, 1, false⟩,
   ⟨2837, 2901, 512, 43, 9, 1, false⟩, ⟨2901, 2965, 512, 43, 8, 1, false⟩,
   ⟨2965, 3029, 512, 43, 8, 1, false⟩, ⟨3029, 3093, 512, 43, 8, 1, false⟩,
   ⟨3093, 3157, 512, 42, 7, 1, false⟩, ⟨3157, 3221, 512, 42, 7, 1, false⟩,
   ⟨3221, 3349, 512, 42, 10, 1, false⟩, ⟨3349, 3477, 512, 42, 8, 1, false⟩,
   ⟨3477, 3605, 512, 42, 8, 1, false⟩, ⟨3605, 3733, 512, 41, 7, 1, false⟩,
   ⟨3733, 3861, 512, 41, 7, 1, false⟩, ⟨3861, 3989, 512, 41, 7, 1, false⟩,
   ⟨3989, 4117, 512, 41, 7, 1, false⟩, ⟨4117, 4245, 512, 40, 6, 1, false⟩,
   ⟨4245, 4373, 512, 40, 6, 1, false⟩, ⟨4373, 4501, 512, 40, 6, 1, false⟩,
   ⟨4501, 4629, 512, 40, 5, 1, false⟩, ⟨4629, 4757, 512, 39, 5, 1, false⟩,
   ⟨4757, 4885, 512, 39, 5, 1, false⟩, ⟨4885, 5141, 512, 39, 9, 1, false⟩,
   ⟨5141, 5397, 512, 38, 7, 1, false⟩, ⟨5397, 5653, 512, 38, 7, 1, false⟩,
   ⟨5653, 5909, 512, 37, 6, 1, false⟩, ⟨5909, 6165, 512, 37, 6, 1, false⟩,
   ⟨6165, 6421, 512, 36, 5, 1, false⟩, ⟨6421, 6677, 512, 36, 5, 1, false⟩,
   ⟨6677, 6933, 512, 35, 5, 1, false⟩, ⟨6933, 7189, 512, 35, 5, 1, false⟩,
   ⟨7189, 7445, 512, 34, 5, 1, false⟩, ⟨7445, 7701, 512, 34, 5, 1, false⟩,
   ⟨7701, 7957, 512, 33, 5, 1, false⟩, ⟨7957, 8213, 512, 33, 4, 1, false⟩,
   ⟨8213, 8725, 512, 32, 8, 1, false⟩, ⟨8725, 9237, 512, 31, 6, 1, false⟩,
   ⟨9237, 9749, 512, 30, 5, 1, false⟩, ⟨9749, 10261, 512, 29, 5, 1, false⟩,
   ⟨10261, 10773, 512, 28, 6, 0, false⟩, ⟨10773, 11285, 512, 27, 5, 0, false⟩,
   ⟨11285, 11797, 512, 26, 5, 0, false⟩, ⟨11797, 12309, 512, 25, 5, 0, false⟩,
   ⟨12309, 12821, 512, 24, 4, 0, false⟩, ⟨12821, 13333, 512, 23, 4, 0, false⟩,
   ⟨13333, 13845, 512, 22, 4, 0, false⟩, ⟨13845, 14869, 512, 21, 7, 1, false⟩,
   ⟨14869, 15893, 512, 19, 6, 0, false⟩, ⟨15893, 16917, 512, 17, 5, 0, false⟩,
   ⟨16917, 17941, 512, 15, 5, 0, false⟩, ⟨17941, 18965, 512, 13, 5, 0, false⟩,
   ⟨18965, 19989, 512, 11, 5, 0, false⟩, ⟨19989, 21013, 512, 9, 4, 0, false⟩,
   ⟨21013, 22037, 512, 7, 4, 0, false⟩, ⟨22037, 23061, 512, 5, 4, 0, false⟩,
   ⟨23061, 24576, 512, 3, 3, 0, false⟩]
theorem pcp063_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 2 48 1 24576 512 2327 512 pcp063_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od2_s1_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp063_od2_s1 :
    OnRect 1027 1030 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp063_alpha 48 1 2
        2327 512 24576 512) :=
  pcp063_oddSeg 2 2327 512 (by decide) 24576 512 (by decide)
    pcp063_od2_s1_boxes rfl pcp063_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
