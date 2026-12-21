/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od6_s0_0 :
    pcp006_odBoxOk 6
      ⟨56, 57, 8, 41, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_1 :
    pcp006_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_2 :
    pcp006_odBoxOk 6
      ⟨58, 59, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_3 :
    pcp006_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_4 :
    pcp006_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_5 :
    pcp006_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_6 :
    pcp006_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_7 :
    pcp006_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_8 :
    pcp006_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_9 :
    pcp006_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_10 :
    pcp006_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_11 :
    pcp006_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_12 :
    pcp006_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_13 :
    pcp006_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_14 :
    pcp006_odBoxOk 6
      ⟨500, 501, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_15 :
    pcp006_odBoxOk 6
      ⟨501, 502, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_16 :
    pcp006_odBoxOk 6
      ⟨1004, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_17 :
    pcp006_odBoxOk 6
      ⟨2010, 2011, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s0_18 :
    pcp006_odBoxOk 6
      ⟨4022, 4023, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp006_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 10, 4, true⟩, ⟨57, 58, 8, 41, 10, 1, true⟩, ⟨58, 59, 8, 41, 11, 1, true⟩,
   ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨121, 122, 16, 41, 11, 1, false⟩,
   ⟨244, 245, 32, 41, 9, 1, false⟩, ⟨245, 246, 32, 41, 10, 1, false⟩,
   ⟨246, 247, 32, 41, 10, 1, false⟩, ⟨247, 248, 32, 41, 11, 1, false⟩,
   ⟨248, 249, 32, 41, 11, 1, false⟩, ⟨498, 499, 64, 41, 11, 1, false⟩,
   ⟨499, 500, 64, 41, 11, 1, false⟩, ⟨500, 501, 64, 41, 12, 1, false⟩,
   ⟨501, 502, 64, 41, 14, 1, false⟩, ⟨1004, 1005, 128, 41, 13, 1, false⟩,
   ⟨2010, 2011, 256, 47, 14, 1, false⟩, ⟨4022, 4023, 512, 47, 15, 1, false⟩]
theorem pcp006_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 6 48 1 4023 512 56 8 pcp006_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od6_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 6
        56 8 4023 512) :=
  pcp006_oddSeg 6 56 8 (by decide) 4023 512 (by decide)
    pcp006_od6_s0_boxes rfl pcp006_od6_s0_ok

theorem pcp006_od6_s1_0 :
    pcp006_odBoxOk 6
      ⟨4047, 4049, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_1 :
    pcp006_odBoxOk 6
      ⟨4049, 4053, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_2 :
    pcp006_odBoxOk 6
      ⟨4053, 4061, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_3 :
    pcp006_odBoxOk 6
      ⟨4061, 4069, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_4 :
    pcp006_odBoxOk 6
      ⟨4069, 4077, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_5 :
    pcp006_odBoxOk 6
      ⟨4077, 4093, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_6 :
    pcp006_odBoxOk 6
      ⟨4093, 4109, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_7 :
    pcp006_odBoxOk 6
      ⟨4109, 4125, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_8 :
    pcp006_odBoxOk 6
      ⟨4125, 4141, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_9 :
    pcp006_odBoxOk 6
      ⟨4141, 4173, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_10 :
    pcp006_odBoxOk 6
      ⟨4173, 4205, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_11 :
    pcp006_odBoxOk 6
      ⟨4205, 4237, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_12 :
    pcp006_odBoxOk 6
      ⟨4237, 4269, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_13 :
    pcp006_odBoxOk 6
      ⟨4269, 4301, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_14 :
    pcp006_odBoxOk 6
      ⟨4301, 4333, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_15 :
    pcp006_odBoxOk 6
      ⟨4333, 4365, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_16 :
    pcp006_odBoxOk 6
      ⟨4365, 4429, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_17 :
    pcp006_odBoxOk 6
      ⟨4429, 4493, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_18 :
    pcp006_odBoxOk 6
      ⟨4493, 4557, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_19 :
    pcp006_odBoxOk 6
      ⟨4557, 4621, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_20 :
    pcp006_odBoxOk 6
      ⟨4621, 4685, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_21 :
    pcp006_odBoxOk 6
      ⟨4685, 4749, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_22 :
    pcp006_odBoxOk 6
      ⟨4749, 4813, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_23 :
    pcp006_odBoxOk 6
      ⟨4813, 4877, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_24 :
    pcp006_odBoxOk 6
      ⟨4877, 4941, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_25 :
    pcp006_odBoxOk 6
      ⟨4941, 5005, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_26 :
    pcp006_odBoxOk 6
      ⟨5005, 5069, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_27 :
    pcp006_odBoxOk 6
      ⟨5069, 5133, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_28 :
    pcp006_odBoxOk 6
      ⟨5133, 5197, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_29 :
    pcp006_odBoxOk 6
      ⟨5197, 5261, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_30 :
    pcp006_odBoxOk 6
      ⟨5261, 5325, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_31 :
    pcp006_odBoxOk 6
      ⟨5325, 5389, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_32 :
    pcp006_odBoxOk 6
      ⟨5389, 5453, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_33 :
    pcp006_odBoxOk 6
      ⟨5453, 5517, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_34 :
    pcp006_odBoxOk 6
      ⟨5517, 5581, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_35 :
    pcp006_odBoxOk 6
      ⟨5581, 5645, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_36 :
    pcp006_odBoxOk 6
      ⟨5645, 5709, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_37 :
    pcp006_odBoxOk 6
      ⟨5709, 5773, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_38 :
    pcp006_odBoxOk 6
      ⟨5773, 5837, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_39 :
    pcp006_odBoxOk 6
      ⟨5837, 5869, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_40 :
    pcp006_odBoxOk 6
      ⟨5869, 5901, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_41 :
    pcp006_odBoxOk 6
      ⟨5901, 5933, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_42 :
    pcp006_odBoxOk 6
      ⟨5933, 5965, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_43 :
    pcp006_odBoxOk 6
      ⟨5965, 5997, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_44 :
    pcp006_odBoxOk 6
      ⟨5997, 6029, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_45 :
    pcp006_odBoxOk 6
      ⟨6029, 6061, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_46 :
    pcp006_odBoxOk 6
      ⟨6061, 6093, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_47 :
    pcp006_odBoxOk 6
      ⟨6093, 6125, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_48 :
    pcp006_odBoxOk 6
      ⟨6125, 6157, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_49 :
    pcp006_odBoxOk 6
      ⟨6157, 6189, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_50 :
    pcp006_odBoxOk 6
      ⟨6189, 6205, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_51 :
    pcp006_odBoxOk 6
      ⟨6205, 6221, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_52 :
    pcp006_odBoxOk 6
      ⟨6221, 6237, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_53 :
    pcp006_odBoxOk 6
      ⟨6237, 6253, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_54 :
    pcp006_odBoxOk 6
      ⟨6253, 6269, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_55 :
    pcp006_odBoxOk 6
      ⟨6269, 6285, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_56 :
    pcp006_odBoxOk 6
      ⟨6285, 6301, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_57 :
    pcp006_odBoxOk 6
      ⟨6301, 6317, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_58 :
    pcp006_odBoxOk 6
      ⟨6317, 6333, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_59 :
    pcp006_odBoxOk 6
      ⟨6333, 6349, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_60 :
    pcp006_odBoxOk 6
      ⟨6349, 6365, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_61 :
    pcp006_odBoxOk 6
      ⟨6365, 6381, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_62 :
    pcp006_odBoxOk 6
      ⟨6381, 6413, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_63 :
    pcp006_odBoxOk 6
      ⟨6413, 6445, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_64 :
    pcp006_odBoxOk 6
      ⟨6445, 6477, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_65 :
    pcp006_odBoxOk 6
      ⟨6477, 6509, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_66 :
    pcp006_odBoxOk 6
      ⟨6509, 6541, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_67 :
    pcp006_odBoxOk 6
      ⟨6541, 6573, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_68 :
    pcp006_odBoxOk 6
      ⟨6573, 6605, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_69 :
    pcp006_odBoxOk 6
      ⟨6605, 6637, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_70 :
    pcp006_odBoxOk 6
      ⟨6637, 6701, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_71 :
    pcp006_odBoxOk 6
      ⟨6701, 6765, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_72 :
    pcp006_odBoxOk 6
      ⟨6765, 6829, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_73 :
    pcp006_odBoxOk 6
      ⟨6829, 6893, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_74 :
    pcp006_odBoxOk 6
      ⟨6893, 6957, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_75 :
    pcp006_odBoxOk 6
      ⟨6957, 7021, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_76 :
    pcp006_odBoxOk 6
      ⟨7021, 7085, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_77 :
    pcp006_odBoxOk 6
      ⟨7085, 7149, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_78 :
    pcp006_odBoxOk 6
      ⟨7149, 7213, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_79 :
    pcp006_odBoxOk 6
      ⟨7213, 7341, 512, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_80 :
    pcp006_odBoxOk 6
      ⟨7341, 7469, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_81 :
    pcp006_odBoxOk 6
      ⟨7469, 7597, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_82 :
    pcp006_odBoxOk 6
      ⟨7597, 7725, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_83 :
    pcp006_odBoxOk 6
      ⟨7725, 7853, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_84 :
    pcp006_odBoxOk 6
      ⟨7853, 7981, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_85 :
    pcp006_odBoxOk 6
      ⟨7981, 8109, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_86 :
    pcp006_odBoxOk 6
      ⟨8109, 8237, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_87 :
    pcp006_odBoxOk 6
      ⟨8237, 8365, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_88 :
    pcp006_odBoxOk 6
      ⟨8365, 8493, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_89 :
    pcp006_odBoxOk 6
      ⟨8493, 8621, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_90 :
    pcp006_odBoxOk 6
      ⟨8621, 8877, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_91 :
    pcp006_odBoxOk 6
      ⟨8877, 9133, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_92 :
    pcp006_odBoxOk 6
      ⟨9133, 9389, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_93 :
    pcp006_odBoxOk 6
      ⟨9389, 9645, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_94 :
    pcp006_odBoxOk 6
      ⟨9645, 9901, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_95 :
    pcp006_odBoxOk 6
      ⟨9901, 10157, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_96 :
    pcp006_odBoxOk 6
      ⟨10157, 10413, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_97 :
    pcp006_odBoxOk 6
      ⟨10413, 10669, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_98 :
    pcp006_odBoxOk 6
      ⟨10669, 10925, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_99 :
    pcp006_odBoxOk 6
      ⟨10925, 11181, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_100 :
    pcp006_odBoxOk 6
      ⟨11181, 11437, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_101 :
    pcp006_odBoxOk 6
      ⟨11437, 11693, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_102 :
    pcp006_odBoxOk 6
      ⟨11693, 11949, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_103 :
    pcp006_odBoxOk 6
      ⟨11949, 12461, 512, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_104 :
    pcp006_odBoxOk 6
      ⟨12461, 12973, 512, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_105 :
    pcp006_odBoxOk 6
      ⟨12973, 13485, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_106 :
    pcp006_odBoxOk 6
      ⟨13485, 13997, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_107 :
    pcp006_odBoxOk 6
      ⟨13997, 14509, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_108 :
    pcp006_odBoxOk 6
      ⟨14509, 15021, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_109 :
    pcp006_odBoxOk 6
      ⟨15021, 15533, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_110 :
    pcp006_odBoxOk 6
      ⟨15533, 16045, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_111 :
    pcp006_odBoxOk 6
      ⟨16045, 16557, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_112 :
    pcp006_odBoxOk 6
      ⟨16557, 17069, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_113 :
    pcp006_odBoxOk 6
      ⟨17069, 17581, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_114 :
    pcp006_odBoxOk 6
      ⟨17581, 18093, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_115 :
    pcp006_odBoxOk 6
      ⟨18093, 18605, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_116 :
    pcp006_odBoxOk 6
      ⟨18605, 19117, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_117 :
    pcp006_odBoxOk 6
      ⟨19117, 19629, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_118 :
    pcp006_odBoxOk 6
      ⟨19629, 20653, 512, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_119 :
    pcp006_odBoxOk 6
      ⟨20653, 21677, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_120 :
    pcp006_odBoxOk 6
      ⟨21677, 22701, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_121 :
    pcp006_odBoxOk 6
      ⟨45402, 47277, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od6_s1_122 :
    pcp006_odBoxOk 6
      ⟨47277, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨4047, 4049, 512, 47, 13, 1, false⟩, ⟨4049, 4053, 512, 41, 13, 1, false⟩,
   ⟨4053, 4061, 512, 41, 13, 1, false⟩, ⟨4061, 4069, 512, 41, 12, 1, false⟩,
   ⟨4069, 4077, 512, 41, 11, 1, false⟩, ⟨4077, 4093, 512, 41, 12, 1, false⟩,
   ⟨4093, 4109, 512, 41, 11, 1, false⟩, ⟨4109, 4125, 512, 40, 10, 1, false⟩,
   ⟨4125, 4141, 512, 40, 10, 1, false⟩, ⟨4141, 4173, 512, 40, 11, 1, false⟩,
   ⟨4173, 4205, 512, 40, 10, 1, false⟩, ⟨4205, 4237, 512, 40, 9, 1, false⟩,
   ⟨4237, 4269, 512, 40, 9, 1, false⟩, ⟨4269, 4301, 512, 40, 8, 1, false⟩,
   ⟨4301, 4333, 512, 40, 8, 1, false⟩, ⟨4333, 4365, 512, 40, 8, 1, false⟩,
   ⟨4365, 4429, 512, 40, 10, 1, false⟩, ⟨4429, 4493, 512, 40, 9, 1, false⟩,
   ⟨4493, 4557, 512, 40, 8, 1, false⟩, ⟨4557, 4621, 512, 40, 8, 1, false⟩,
   ⟨4621, 4685, 512, 39, 8, 1, false⟩, ⟨4685, 4749, 512, 39, 8, 1, false⟩,
   ⟨4749, 4813, 512, 39, 7, 1, false⟩, ⟨4813, 4877, 512, 39, 7, 1, false⟩,
   ⟨4877, 4941, 512, 39, 7, 1, false⟩, ⟨4941, 5005, 512, 39, 7, 1, false⟩,
   ⟨5005, 5069, 512, 39, 7, 1, false⟩, ⟨5069, 5133, 512, 39, 7, 1, false⟩,
   ⟨5133, 5197, 512, 38, 7, 1, false⟩, ⟨5197, 5261, 512, 38, 7, 1, false⟩,
   ⟨5261, 5325, 512, 38, 7, 1, false⟩, ⟨5325, 5389, 512, 38, 7, 1, false⟩,
   ⟨5389, 5453, 512, 38, 7, 1, false⟩, ⟨5453, 5517, 512, 38, 7, 1, false⟩,
   ⟨5517, 5581, 512, 38, 7, 1, false⟩, ⟨5581, 5645, 512, 38, 8, 1, false⟩,
   ⟨5645, 5709, 512, 37, 8, 1, false⟩, ⟨5709, 5773, 512, 37, 8, 1, false⟩,
   ⟨5773, 5837, 512, 37, 9, 1, false⟩, ⟨5837, 5869, 512, 37, 7, 1, false⟩,
   ⟨5869, 5901, 512, 37, 7, 1, false⟩, ⟨5901, 5933, 512, 37, 7, 1, false⟩,
   ⟨5933, 5965, 512, 37, 7, 1, false⟩, ⟨5965, 5997, 512, 37, 8, 1, false⟩,
   ⟨5997, 6029, 512, 37, 8, 1, false⟩, ⟨6029, 6061, 512, 37, 8, 1, false⟩,
   ⟨6061, 6093, 512, 37, 9, 1, false⟩, ⟨6093, 6125, 512, 37, 9, 1, false⟩,
   ⟨6125, 6157, 512, 37, 9, 1, false⟩, ⟨6157, 6189, 512, 36, 11, 1, false⟩,
   ⟨6189, 6205, 512, 36, 9, 1, false⟩, ⟨6205, 6221, 512, 36, 9, 1, false⟩,
   ⟨6221, 6237, 512, 36, 9, 1, false⟩, ⟨6237, 6253, 512, 36, 9, 1, false⟩,
   ⟨6253, 6269, 512, 36, 9, 1, false⟩, ⟨6269, 6285, 512, 36, 9, 1, false⟩,
   ⟨6285, 6301, 512, 36, 9, 1, false⟩, ⟨6301, 6317, 512, 36, 9, 1, false⟩,
   ⟨6317, 6333, 512, 36, 9, 1, false⟩, ⟨6333, 6349, 512, 36, 9, 1, false⟩]
def pcp006_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6349, 6365, 512, 36, 9, 1, false⟩, ⟨6365, 6381, 512, 36, 8, 1, false⟩,
   ⟨6381, 6413, 512, 36, 11, 1, false⟩, ⟨6413, 6445, 512, 36, 9, 1, false⟩,
   ⟨6445, 6477, 512, 36, 9, 1, false⟩, ⟨6477, 6509, 512, 36, 8, 1, false⟩,
   ⟨6509, 6541, 512, 36, 8, 1, false⟩, ⟨6541, 6573, 512, 36, 7, 1, false⟩,
   ⟨6573, 6605, 512, 36, 7, 1, false⟩, ⟨6605, 6637, 512, 36, 7, 1, false⟩,
   ⟨6637, 6701, 512, 36, 9, 1, false⟩, ⟨6701, 6765, 512, 35, 8, 1, false⟩,
   ⟨6765, 6829, 512, 35, 7, 1, false⟩, ⟨6829, 6893, 512, 35, 7, 1, false⟩,
   ⟨6893, 6957, 512, 35, 7, 1, false⟩, ⟨6957, 7021, 512, 35, 7, 1, false⟩,
   ⟨7021, 7085, 512, 35, 6, 1, false⟩, ⟨7085, 7149, 512, 35, 6, 1, false⟩,
   ⟨7149, 7213, 512, 35, 6, 1, false⟩, ⟨7213, 7341, 512, 34, 9, 1, false⟩,
   ⟨7341, 7469, 512, 34, 7, 1, false⟩, ⟨7469, 7597, 512, 34, 7, 1, false⟩,
   ⟨7597, 7725, 512, 34, 6, 1, false⟩, ⟨7725, 7853, 512, 33, 6, 1, false⟩,
   ⟨7853, 7981, 512, 33, 6, 1, false⟩, ⟨7981, 8109, 512, 33, 5, 1, false⟩,
   ⟨8109, 8237, 512, 33, 5, 1, false⟩, ⟨8237, 8365, 512, 32, 5, 1, false⟩,
   ⟨8365, 8493, 512, 32, 5, 1, false⟩, ⟨8493, 8621, 512, 32, 5, 1, false⟩,
   ⟨8621, 8877, 512, 32, 8, 1, false⟩, ⟨8877, 9133, 512, 31, 7, 1, false⟩,
   ⟨9133, 9389, 512, 31, 6, 1, false⟩, ⟨9389, 9645, 512, 30, 5, 1, false⟩,
   ⟨9645, 9901, 512, 30, 5, 1, false⟩, ⟨9901, 10157, 512, 29, 5, 1, false⟩,
   ⟨10157, 10413, 512, 29, 6, 0, false⟩, ⟨10413, 10669, 512, 28, 5, 0, false⟩,
   ⟨10669, 10925, 512, 28, 5, 0, false⟩, ⟨10925, 11181, 512, 27, 5, 0, false⟩,
   ⟨11181, 11437, 512, 27, 5, 0, false⟩, ⟨11437, 11693, 512, 26, 5, 0, false⟩,
   ⟨11693, 11949, 512, 26, 5, 0, false⟩, ⟨11949, 12461, 512, 25, 8, 1, false⟩,
   ⟨12461, 12973, 512, 24, 6, 1, false⟩, ⟨12973, 13485, 512, 23, 6, 0, false⟩,
   ⟨13485, 13997, 512, 22, 5, 0, false⟩, ⟨13997, 14509, 512, 21, 5, 0, false⟩,
   ⟨14509, 15021, 512, 20, 5, 0, false⟩, ⟨15021, 15533, 512, 19, 5, 0, false⟩,
   ⟨15533, 16045, 512, 18, 5, 0, false⟩, ⟨16045, 16557, 512, 17, 5, 0, false⟩,
   ⟨16557, 17069, 512, 16, 5, 0, false⟩, ⟨17069, 17581, 512, 15, 4, 0, false⟩,
   ⟨17581, 18093, 512, 14, 4, 0, false⟩, ⟨18093, 18605, 512, 13, 4, 0, false⟩,
   ⟨18605, 19117, 512, 12, 4, 0, false⟩, ⟨19117, 19629, 512, 11, 4, 0, false⟩,
   ⟨19629, 20653, 512, 10, 7, 1, false⟩, ⟨20653, 21677, 512, 8, 5, 0, false⟩]
def pcp006_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨21677, 22701, 512, 6, 5, 0, false⟩, ⟨45402, 47277, 1024, 4, 4, 0, false⟩,
   ⟨47277, 49152, 1024, 2, 2, 0, false⟩]
def pcp006_od6_s1_boxes : List OddFastBox :=
  pcp006_od6_s1_boxes_c0 ++ pcp006_od6_s1_boxes_c1 ++ pcp006_od6_s1_boxes_c2
private theorem pcp006_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 6 48 1 49152 1024
      6349 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 6 48 1 49152 1024
      4047 512 (pcp006_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_59 <|
  hr
private theorem pcp006_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 6 48 1 49152 1024
      21677 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 6 48 1 49152 1024
      6349 512 (pcp006_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_119 <|
  hr
private theorem pcp006_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 6 48 1 49152 1024
      21677 512 pcp006_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od6_s1_122 <|
  checkOddSegFast_nil (by decide)
theorem pcp006_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 6 48 1 49152 1024
      4047 512 pcp006_od6_s1_boxes = true :=
  pcp006_od6_s1_ok_s0 <|
  pcp006_od6_s1_ok_s1 <|
  pcp006_od6_s1_ok_last

theorem pcp006_od6_s1 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 6
        4047 512 49152 1024) :=
  pcp006_oddSeg 6 4047 512 (by decide) 49152 1024 (by decide)
    pcp006_od6_s1_boxes rfl pcp006_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
