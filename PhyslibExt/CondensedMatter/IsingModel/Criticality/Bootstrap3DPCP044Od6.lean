/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_od6_s0_0 :
    pcp044_odBoxOk 6
      ⟨112, 113, 16, 41, 14, 2, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_1 :
    pcp044_odBoxOk 6
      ⟨226, 227, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_2 :
    pcp044_odBoxOk 6
      ⟨227, 228, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_3 :
    pcp044_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_4 :
    pcp044_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_5 :
    pcp044_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_6 :
    pcp044_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_7 :
    pcp044_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_8 :
    pcp044_odBoxOk 6
      ⟨233, 234, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_9 :
    pcp044_odBoxOk 6
      ⟨468, 469, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_10 :
    pcp044_odBoxOk 6
      ⟨469, 470, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_11 :
    pcp044_odBoxOk 6
      ⟨470, 471, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_12 :
    pcp044_odBoxOk 6
      ⟨942, 943, 128, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_13 :
    pcp044_odBoxOk 6
      ⟨1886, 1887, 256, 47, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od6_s0_14 :
    pcp044_odBoxOk 6
      ⟨3774, 3775, 512, 47, 16, 4, true⟩ = true := by
  decide +kernel
def pcp044_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 14, 2, true⟩, ⟨226, 227, 32, 41, 10, 1, true⟩,
   ⟨227, 228, 32, 41, 10, 1, true⟩, ⟨228, 229, 32, 41, 10, 1, true⟩,
   ⟨229, 230, 32, 41, 10, 1, true⟩, ⟨230, 231, 32, 41, 10, 1, true⟩,
   ⟨231, 232, 32, 41, 11, 1, true⟩, ⟨232, 233, 32, 41, 11, 1, true⟩,
   ⟨233, 234, 32, 41, 12, 1, true⟩, ⟨468, 469, 64, 41, 11, 1, true⟩,
   ⟨469, 470, 64, 41, 12, 1, true⟩, ⟨470, 471, 64, 41, 13, 1, true⟩,
   ⟨942, 943, 128, 41, 14, 1, true⟩, ⟨1886, 1887, 256, 47, 13, 4, true⟩,
   ⟨3774, 3775, 512, 47, 16, 4, true⟩]
theorem pcp044_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 6 48 1 3775 512 112 16 pcp044_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od6_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 6
        112 16 3775 512) :=
  pcp044_oddSeg 6 112 16 (by decide) 3775 512 (by decide)
    pcp044_od6_s0_boxes rfl pcp044_od6_s0_ok

theorem pcp044_od6_s1_0 :
    pcp044_odBoxOk 6
      ⟨3999, 4001, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_1 :
    pcp044_odBoxOk 6
      ⟨4001, 4005, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_2 :
    pcp044_odBoxOk 6
      ⟨4005, 4013, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_3 :
    pcp044_odBoxOk 6
      ⟨4013, 4021, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_4 :
    pcp044_odBoxOk 6
      ⟨4021, 4029, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_5 :
    pcp044_odBoxOk 6
      ⟨4029, 4045, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_6 :
    pcp044_odBoxOk 6
      ⟨4045, 4061, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_7 :
    pcp044_odBoxOk 6
      ⟨4061, 4077, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_8 :
    pcp044_odBoxOk 6
      ⟨4077, 4093, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_9 :
    pcp044_odBoxOk 6
      ⟨4093, 4109, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_10 :
    pcp044_odBoxOk 6
      ⟨4109, 4125, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_11 :
    pcp044_odBoxOk 6
      ⟨4125, 4141, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_12 :
    pcp044_odBoxOk 6
      ⟨4141, 4157, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_13 :
    pcp044_odBoxOk 6
      ⟨4157, 4173, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_14 :
    pcp044_odBoxOk 6
      ⟨4173, 4205, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_15 :
    pcp044_odBoxOk 6
      ⟨4205, 4237, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_16 :
    pcp044_odBoxOk 6
      ⟨4237, 4269, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_17 :
    pcp044_odBoxOk 6
      ⟨4269, 4301, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_18 :
    pcp044_odBoxOk 6
      ⟨4301, 4333, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_19 :
    pcp044_odBoxOk 6
      ⟨4333, 4365, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_20 :
    pcp044_odBoxOk 6
      ⟨4365, 4397, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_21 :
    pcp044_odBoxOk 6
      ⟨4397, 4429, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_22 :
    pcp044_odBoxOk 6
      ⟨4429, 4461, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_23 :
    pcp044_odBoxOk 6
      ⟨4461, 4493, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_24 :
    pcp044_odBoxOk 6
      ⟨4493, 4525, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_25 :
    pcp044_odBoxOk 6
      ⟨4525, 4557, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_26 :
    pcp044_odBoxOk 6
      ⟨4557, 4589, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_27 :
    pcp044_odBoxOk 6
      ⟨4589, 4621, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_28 :
    pcp044_odBoxOk 6
      ⟨4621, 4653, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_29 :
    pcp044_odBoxOk 6
      ⟨4653, 4685, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_30 :
    pcp044_odBoxOk 6
      ⟨4685, 4717, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_31 :
    pcp044_odBoxOk 6
      ⟨4717, 4749, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_32 :
    pcp044_odBoxOk 6
      ⟨4749, 4781, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_33 :
    pcp044_odBoxOk 6
      ⟨4781, 4813, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_34 :
    pcp044_odBoxOk 6
      ⟨4813, 4877, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_35 :
    pcp044_odBoxOk 6
      ⟨4877, 4941, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_36 :
    pcp044_odBoxOk 6
      ⟨4941, 5005, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_37 :
    pcp044_odBoxOk 6
      ⟨5005, 5069, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_38 :
    pcp044_odBoxOk 6
      ⟨5069, 5133, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_39 :
    pcp044_odBoxOk 6
      ⟨5133, 5197, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_40 :
    pcp044_odBoxOk 6
      ⟨5197, 5261, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_41 :
    pcp044_odBoxOk 6
      ⟨5261, 5325, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_42 :
    pcp044_odBoxOk 6
      ⟨5325, 5389, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_43 :
    pcp044_odBoxOk 6
      ⟨5389, 5453, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_44 :
    pcp044_odBoxOk 6
      ⟨5453, 5517, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_45 :
    pcp044_odBoxOk 6
      ⟨5517, 5581, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_46 :
    pcp044_odBoxOk 6
      ⟨5581, 5645, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_47 :
    pcp044_odBoxOk 6
      ⟨5645, 5709, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_48 :
    pcp044_odBoxOk 6
      ⟨5709, 5773, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_49 :
    pcp044_odBoxOk 6
      ⟨5773, 5837, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_50 :
    pcp044_odBoxOk 6
      ⟨5837, 5901, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_51 :
    pcp044_odBoxOk 6
      ⟨5901, 5965, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_52 :
    pcp044_odBoxOk 6
      ⟨5965, 6029, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_53 :
    pcp044_odBoxOk 6
      ⟨6029, 6093, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_54 :
    pcp044_odBoxOk 6
      ⟨6093, 6157, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_55 :
    pcp044_odBoxOk 6
      ⟨6157, 6221, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_56 :
    pcp044_odBoxOk 6
      ⟨6221, 6285, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_57 :
    pcp044_odBoxOk 6
      ⟨6285, 6349, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_58 :
    pcp044_odBoxOk 6
      ⟨6349, 6413, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_59 :
    pcp044_odBoxOk 6
      ⟨6413, 6477, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_60 :
    pcp044_odBoxOk 6
      ⟨6477, 6541, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_61 :
    pcp044_odBoxOk 6
      ⟨6541, 6605, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_62 :
    pcp044_odBoxOk 6
      ⟨6605, 6669, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_63 :
    pcp044_odBoxOk 6
      ⟨6669, 6733, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_64 :
    pcp044_odBoxOk 6
      ⟨6733, 6797, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_65 :
    pcp044_odBoxOk 6
      ⟨6797, 6861, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_66 :
    pcp044_odBoxOk 6
      ⟨6861, 6925, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_67 :
    pcp044_odBoxOk 6
      ⟨6925, 6989, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_68 :
    pcp044_odBoxOk 6
      ⟨6989, 7053, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_69 :
    pcp044_odBoxOk 6
      ⟨7053, 7181, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_70 :
    pcp044_odBoxOk 6
      ⟨7181, 7309, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_71 :
    pcp044_odBoxOk 6
      ⟨7309, 7437, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_72 :
    pcp044_odBoxOk 6
      ⟨7437, 7565, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_73 :
    pcp044_odBoxOk 6
      ⟨7565, 7693, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_74 :
    pcp044_odBoxOk 6
      ⟨7693, 7821, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_75 :
    pcp044_odBoxOk 6
      ⟨7821, 7949, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_76 :
    pcp044_odBoxOk 6
      ⟨7949, 8077, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_77 :
    pcp044_odBoxOk 6
      ⟨8077, 8205, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_78 :
    pcp044_odBoxOk 6
      ⟨8205, 8333, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_79 :
    pcp044_odBoxOk 6
      ⟨8333, 8461, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_80 :
    pcp044_odBoxOk 6
      ⟨8461, 8589, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_81 :
    pcp044_odBoxOk 6
      ⟨8589, 8717, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_82 :
    pcp044_odBoxOk 6
      ⟨8717, 8845, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_83 :
    pcp044_odBoxOk 6
      ⟨8845, 8973, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_84 :
    pcp044_odBoxOk 6
      ⟨8973, 9101, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_85 :
    pcp044_odBoxOk 6
      ⟨9101, 9229, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_86 :
    pcp044_odBoxOk 6
      ⟨9229, 9485, 512, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_87 :
    pcp044_odBoxOk 6
      ⟨9485, 9741, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_88 :
    pcp044_odBoxOk 6
      ⟨9741, 9997, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_89 :
    pcp044_odBoxOk 6
      ⟨9997, 10253, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_90 :
    pcp044_odBoxOk 6
      ⟨10253, 10509, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_91 :
    pcp044_odBoxOk 6
      ⟨10509, 10765, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_92 :
    pcp044_odBoxOk 6
      ⟨10765, 11021, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_93 :
    pcp044_odBoxOk 6
      ⟨11021, 11277, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_94 :
    pcp044_odBoxOk 6
      ⟨11277, 11533, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_95 :
    pcp044_odBoxOk 6
      ⟨11533, 11789, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_96 :
    pcp044_odBoxOk 6
      ⟨11789, 12045, 512, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_97 :
    pcp044_odBoxOk 6
      ⟨12045, 12301, 512, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_98 :
    pcp044_odBoxOk 6
      ⟨12301, 12557, 512, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_99 :
    pcp044_odBoxOk 6
      ⟨12557, 12813, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_100 :
    pcp044_odBoxOk 6
      ⟨12813, 13069, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_101 :
    pcp044_odBoxOk 6
      ⟨13069, 13581, 512, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_102 :
    pcp044_odBoxOk 6
      ⟨13581, 14093, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_103 :
    pcp044_odBoxOk 6
      ⟨14093, 14605, 512, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_104 :
    pcp044_odBoxOk 6
      ⟨14605, 15117, 512, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_105 :
    pcp044_odBoxOk 6
      ⟨15117, 15629, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_106 :
    pcp044_odBoxOk 6
      ⟨15629, 16141, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_107 :
    pcp044_odBoxOk 6
      ⟨16141, 16653, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_108 :
    pcp044_odBoxOk 6
      ⟨16653, 17165, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_109 :
    pcp044_odBoxOk 6
      ⟨17165, 17677, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_110 :
    pcp044_odBoxOk 6
      ⟨17677, 18189, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_111 :
    pcp044_odBoxOk 6
      ⟨18189, 18701, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_112 :
    pcp044_odBoxOk 6
      ⟨18701, 19213, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_113 :
    pcp044_odBoxOk 6
      ⟨19213, 19725, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_114 :
    pcp044_odBoxOk 6
      ⟨19725, 20237, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_115 :
    pcp044_odBoxOk 6
      ⟨20237, 21261, 512, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_116 :
    pcp044_odBoxOk 6
      ⟨21261, 22285, 512, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_117 :
    pcp044_odBoxOk 6
      ⟨22285, 23309, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_118 :
    pcp044_odBoxOk 6
      ⟨46618, 47885, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od6_s1_119 :
    pcp044_odBoxOk 6
      ⟨47885, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp044_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3999, 4001, 512, 47, 14, 1, false⟩, ⟨4001, 4005, 512, 41, 13, 1, false⟩,
   ⟨4005, 4013, 512, 41, 13, 1, false⟩, ⟨4013, 4021, 512, 41, 11, 1, false⟩,
   ⟨4021, 4029, 512, 41, 11, 1, false⟩, ⟨4029, 4045, 512, 41, 13, 1, false⟩,
   ⟨4045, 4061, 512, 41, 11, 1, false⟩, ⟨4061, 4077, 512, 41, 10, 1, false⟩,
   ⟨4077, 4093, 512, 41, 10, 1, false⟩, ⟨4093, 4109, 512, 41, 9, 1, false⟩,
   ⟨4109, 4125, 512, 40, 9, 1, false⟩, ⟨4125, 4141, 512, 40, 9, 1, false⟩,
   ⟨4141, 4157, 512, 40, 9, 1, false⟩, ⟨4157, 4173, 512, 40, 9, 1, false⟩,
   ⟨4173, 4205, 512, 40, 11, 1, false⟩, ⟨4205, 4237, 512, 40, 9, 1, false⟩,
   ⟨4237, 4269, 512, 40, 9, 1, false⟩, ⟨4269, 4301, 512, 40, 9, 1, false⟩,
   ⟨4301, 4333, 512, 40, 9, 1, false⟩, ⟨4333, 4365, 512, 40, 8, 1, false⟩,
   ⟨4365, 4397, 512, 40, 8, 1, false⟩, ⟨4397, 4429, 512, 40, 8, 1, false⟩,
   ⟨4429, 4461, 512, 40, 7, 1, false⟩, ⟨4461, 4493, 512, 40, 7, 1, false⟩,
   ⟨4493, 4525, 512, 40, 7, 1, false⟩, ⟨4525, 4557, 512, 40, 7, 1, false⟩,
   ⟨4557, 4589, 512, 40, 7, 1, false⟩, ⟨4589, 4621, 512, 40, 7, 1, false⟩,
   ⟨4621, 4653, 512, 39, 7, 1, false⟩, ⟨4653, 4685, 512, 39, 7, 1, false⟩,
   ⟨4685, 4717, 512, 39, 7, 1, false⟩, ⟨4717, 4749, 512, 39, 7, 1, false⟩,
   ⟨4749, 4781, 512, 39, 7, 1, false⟩, ⟨4781, 4813, 512, 39, 7, 1, false⟩,
   ⟨4813, 4877, 512, 39, 10, 1, false⟩, ⟨4877, 4941, 512, 39, 9, 1, false⟩,
   ⟨4941, 5005, 512, 39, 9, 1, false⟩, ⟨5005, 5069, 512, 39, 8, 1, false⟩,
   ⟨5069, 5133, 512, 39, 8, 1, false⟩, ⟨5133, 5197, 512, 38, 7, 1, false⟩,
   ⟨5197, 5261, 512, 38, 7, 1, false⟩, ⟨5261, 5325, 512, 38, 7, 1, false⟩,
   ⟨5325, 5389, 512, 38, 7, 1, false⟩, ⟨5389, 5453, 512, 38, 7, 1, false⟩,
   ⟨5453, 5517, 512, 38, 7, 1, false⟩, ⟨5517, 5581, 512, 38, 7, 1, false⟩,
   ⟨5581, 5645, 512, 38, 7, 1, false⟩, ⟨5645, 5709, 512, 37, 7, 1, false⟩,
   ⟨5709, 5773, 512, 37, 7, 1, false⟩, ⟨5773, 5837, 512, 37, 7, 1, false⟩,
   ⟨5837, 5901, 512, 37, 7, 1, false⟩, ⟨5901, 5965, 512, 37, 7, 1, false⟩,
   ⟨5965, 6029, 512, 37, 7, 1, false⟩, ⟨6029, 6093, 512, 37, 7, 1, false⟩,
   ⟨6093, 6157, 512, 37, 7, 1, false⟩, ⟨6157, 6221, 512, 36, 7, 1, false⟩,
   ⟨6221, 6285, 512, 36, 6, 1, false⟩, ⟨6285, 6349, 512, 36, 6, 1, false⟩,
   ⟨6349, 6413, 512, 36, 6, 1, false⟩, ⟨6413, 6477, 512, 36, 6, 1, false⟩]
def pcp044_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6477, 6541, 512, 36, 6, 1, false⟩, ⟨6541, 6605, 512, 36, 5, 1, false⟩,
   ⟨6605, 6669, 512, 36, 5, 1, false⟩, ⟨6669, 6733, 512, 35, 5, 1, false⟩,
   ⟨6733, 6797, 512, 35, 5, 1, false⟩, ⟨6797, 6861, 512, 35, 5, 1, false⟩,
   ⟨6861, 6925, 512, 35, 5, 1, false⟩, ⟨6925, 6989, 512, 35, 5, 1, false⟩,
   ⟨6989, 7053, 512, 35, 5, 1, false⟩, ⟨7053, 7181, 512, 35, 8, 1, false⟩,
   ⟨7181, 7309, 512, 34, 7, 1, false⟩, ⟨7309, 7437, 512, 34, 7, 1, false⟩,
   ⟨7437, 7565, 512, 34, 7, 1, false⟩, ⟨7565, 7693, 512, 34, 6, 1, false⟩,
   ⟨7693, 7821, 512, 33, 5, 1, false⟩, ⟨7821, 7949, 512, 33, 5, 1, false⟩,
   ⟨7949, 8077, 512, 33, 5, 1, false⟩, ⟨8077, 8205, 512, 33, 5, 1, false⟩,
   ⟨8205, 8333, 512, 32, 5, 1, false⟩, ⟨8333, 8461, 512, 32, 5, 1, false⟩,
   ⟨8461, 8589, 512, 32, 5, 1, false⟩, ⟨8589, 8717, 512, 32, 5, 1, false⟩,
   ⟨8717, 8845, 512, 31, 5, 1, false⟩, ⟨8845, 8973, 512, 31, 5, 1, false⟩,
   ⟨8973, 9101, 512, 31, 5, 1, false⟩, ⟨9101, 9229, 512, 31, 5, 1, false⟩,
   ⟨9229, 9485, 512, 30, 7, 1, false⟩, ⟨9485, 9741, 512, 30, 6, 1, false⟩,
   ⟨9741, 9997, 512, 29, 5, 1, false⟩, ⟨9997, 10253, 512, 29, 5, 1, false⟩,
   ⟨10253, 10509, 512, 28, 5, 1, false⟩, ⟨10509, 10765, 512, 28, 5, 1, false⟩,
   ⟨10765, 11021, 512, 27, 5, 1, false⟩, ⟨11021, 11277, 512, 27, 5, 1, false⟩,
   ⟨11277, 11533, 512, 26, 5, 1, false⟩, ⟨11533, 11789, 512, 26, 5, 1, false⟩,
   ⟨11789, 12045, 512, 25, 5, 1, false⟩, ⟨12045, 12301, 512, 25, 4, 1, false⟩,
   ⟨12301, 12557, 512, 24, 4, 1, false⟩, ⟨12557, 12813, 512, 24, 6, 0, false⟩,
   ⟨12813, 13069, 512, 23, 5, 0, false⟩, ⟨13069, 13581, 512, 23, 6, 1, false⟩,
   ⟨13581, 14093, 512, 22, 5, 1, false⟩, ⟨14093, 14605, 512, 21, 5, 1, false⟩,
   ⟨14605, 15117, 512, 20, 7, 0, false⟩, ⟨15117, 15629, 512, 19, 5, 0, false⟩,
   ⟨15629, 16141, 512, 18, 5, 0, false⟩, ⟨16141, 16653, 512, 17, 5, 0, false⟩,
   ⟨16653, 17165, 512, 16, 5, 0, false⟩, ⟨17165, 17677, 512, 15, 5, 0, false⟩,
   ⟨17677, 18189, 512, 14, 5, 0, false⟩, ⟨18189, 18701, 512, 13, 4, 0, false⟩,
   ⟨18701, 19213, 512, 12, 4, 0, false⟩, ⟨19213, 19725, 512, 11, 4, 0, false⟩,
   ⟨19725, 20237, 512, 10, 4, 0, false⟩, ⟨20237, 21261, 512, 9, 7, 1, false⟩,
   ⟨21261, 22285, 512, 7, 6, 0, false⟩, ⟨22285, 23309, 512, 5, 5, 0, false⟩,
   ⟨46618, 47885, 1024, 3, 3, 0, false⟩, ⟨47885, 49152, 1024, 2, 2, 0, false⟩]
def pcp044_od6_s1_boxes : List OddFastBox :=
  pcp044_od6_s1_boxes_c0 ++ pcp044_od6_s1_boxes_c1
private theorem pcp044_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 6 48 1 49152 1024
      6477 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 6 48 1 49152 1024
      3999 512 (pcp044_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_59 <|
  hr
private theorem pcp044_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 6 48 1 49152 1024
      6477 512 pcp044_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od6_s1_119 <|
  checkOddSegFast_nil (by decide)
theorem pcp044_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 6 48 1 49152 1024
      3999 512 pcp044_od6_s1_boxes = true :=
  pcp044_od6_s1_ok_s0 <|
  pcp044_od6_s1_ok_last

theorem pcp044_od6_s1 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 6
        3999 512 49152 1024) :=
  pcp044_oddSeg 6 3999 512 (by decide) 49152 1024 (by decide)
    pcp044_od6_s1_boxes rfl pcp044_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
