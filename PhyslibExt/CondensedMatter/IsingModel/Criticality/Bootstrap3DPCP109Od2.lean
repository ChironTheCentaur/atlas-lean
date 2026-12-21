/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP109Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[609/500,1227/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp109_od2_s0_0 :
    pcp109_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s0_1 :
    pcp109_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s0_2 :
    pcp109_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s0_3 :
    pcp109_odBoxOk 2
      ⟨101, 102, 32, 45, 19, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s0_4 :
    pcp109_odBoxOk 2
      ⟨408, 409, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s0_5 :
    pcp109_odBoxOk 2
      ⟨818, 819, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s0_6 :
    pcp109_odBoxOk 2
      ⟨1638, 1639, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s0_7 :
    pcp109_odBoxOk 2
      ⟨3278, 3279, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp109_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 19, 1, true⟩, ⟨408, 409, 128, 45, 15, 1, true⟩,
   ⟨818, 819, 256, 51, 14, 4, true⟩, ⟨1638, 1639, 512, 51, 15, 4, true⟩,
   ⟨3278, 3279, 1024, 51, 17, 4, true⟩]
theorem pcp109_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 2 48 1 3279 1024 48 16 pcp109_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp109_od2_s0 :
    OnRect 2585 2592 6090 6135 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp109_alpha 48 1 2
        48 16 3279 1024) :=
  pcp109_oddSeg 2 48 16 (by decide) 3279 1024 (by decide)
    pcp109_od2_s0_boxes rfl pcp109_od2_s0_ok

theorem pcp109_od2_s1_0 :
    pcp109_odBoxOk 2
      ⟨3503, 3505, 1024, 51, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_1 :
    pcp109_odBoxOk 2
      ⟨3505, 3509, 1024, 51, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_2 :
    pcp109_odBoxOk 2
      ⟨3509, 3517, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_3 :
    pcp109_odBoxOk 2
      ⟨3517, 3533, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_4 :
    pcp109_odBoxOk 2
      ⟨3533, 3565, 1024, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_5 :
    pcp109_odBoxOk 2
      ⟨3565, 3629, 1024, 45, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_6 :
    pcp109_odBoxOk 2
      ⟨3629, 3661, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_7 :
    pcp109_odBoxOk 2
      ⟨3661, 3693, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_8 :
    pcp109_odBoxOk 2
      ⟨3693, 3725, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_9 :
    pcp109_odBoxOk 2
      ⟨3725, 3789, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_10 :
    pcp109_odBoxOk 2
      ⟨3789, 3853, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_11 :
    pcp109_odBoxOk 2
      ⟨3853, 3917, 1024, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_12 :
    pcp109_odBoxOk 2
      ⟨3917, 3981, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_13 :
    pcp109_odBoxOk 2
      ⟨3981, 4045, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_14 :
    pcp109_odBoxOk 2
      ⟨4045, 4109, 1024, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_15 :
    pcp109_odBoxOk 2
      ⟨4109, 4173, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_16 :
    pcp109_odBoxOk 2
      ⟨4173, 4237, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_17 :
    pcp109_odBoxOk 2
      ⟨4237, 4301, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_18 :
    pcp109_odBoxOk 2
      ⟨4301, 4365, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_19 :
    pcp109_odBoxOk 2
      ⟨4365, 4429, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_20 :
    pcp109_odBoxOk 2
      ⟨4429, 4493, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_21 :
    pcp109_odBoxOk 2
      ⟨4493, 4557, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_22 :
    pcp109_odBoxOk 2
      ⟨4557, 4621, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_23 :
    pcp109_odBoxOk 2
      ⟨4621, 4685, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_24 :
    pcp109_odBoxOk 2
      ⟨4685, 4749, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_25 :
    pcp109_odBoxOk 2
      ⟨4749, 4813, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_26 :
    pcp109_odBoxOk 2
      ⟨4813, 4877, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_27 :
    pcp109_odBoxOk 2
      ⟨4877, 4941, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_28 :
    pcp109_odBoxOk 2
      ⟨4941, 5005, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_29 :
    pcp109_odBoxOk 2
      ⟨5005, 5069, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_30 :
    pcp109_odBoxOk 2
      ⟨5069, 5133, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_31 :
    pcp109_odBoxOk 2
      ⟨5133, 5165, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_32 :
    pcp109_odBoxOk 2
      ⟨5165, 5197, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_33 :
    pcp109_odBoxOk 2
      ⟨5197, 5229, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_34 :
    pcp109_odBoxOk 2
      ⟨5229, 5261, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_35 :
    pcp109_odBoxOk 2
      ⟨5261, 5293, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_36 :
    pcp109_odBoxOk 2
      ⟨5293, 5357, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_37 :
    pcp109_odBoxOk 2
      ⟨5357, 5421, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_38 :
    pcp109_odBoxOk 2
      ⟨5421, 5485, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_39 :
    pcp109_odBoxOk 2
      ⟨5485, 5549, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_40 :
    pcp109_odBoxOk 2
      ⟨5549, 5613, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_41 :
    pcp109_odBoxOk 2
      ⟨5613, 5677, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_42 :
    pcp109_odBoxOk 2
      ⟨5677, 5741, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_43 :
    pcp109_odBoxOk 2
      ⟨5741, 5869, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_44 :
    pcp109_odBoxOk 2
      ⟨5869, 5997, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_45 :
    pcp109_odBoxOk 2
      ⟨5997, 6125, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_46 :
    pcp109_odBoxOk 2
      ⟨6125, 6253, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_47 :
    pcp109_odBoxOk 2
      ⟨6253, 6381, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_48 :
    pcp109_odBoxOk 2
      ⟨6381, 6509, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_49 :
    pcp109_odBoxOk 2
      ⟨6509, 6637, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_50 :
    pcp109_odBoxOk 2
      ⟨6637, 6765, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_51 :
    pcp109_odBoxOk 2
      ⟨6765, 7021, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_52 :
    pcp109_odBoxOk 2
      ⟨7021, 7277, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_53 :
    pcp109_odBoxOk 2
      ⟨7277, 7533, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_54 :
    pcp109_odBoxOk 2
      ⟨7533, 7789, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_55 :
    pcp109_odBoxOk 2
      ⟨7789, 8045, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_56 :
    pcp109_odBoxOk 2
      ⟨8045, 8301, 1024, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_57 :
    pcp109_odBoxOk 2
      ⟨8301, 8557, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_58 :
    pcp109_odBoxOk 2
      ⟨8557, 8813, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_59 :
    pcp109_odBoxOk 2
      ⟨8813, 9069, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_60 :
    pcp109_odBoxOk 2
      ⟨9069, 9325, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_61 :
    pcp109_odBoxOk 2
      ⟨9325, 9581, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_62 :
    pcp109_odBoxOk 2
      ⟨9581, 10093, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_63 :
    pcp109_odBoxOk 2
      ⟨10093, 10605, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_64 :
    pcp109_odBoxOk 2
      ⟨10605, 11117, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_65 :
    pcp109_odBoxOk 2
      ⟨11117, 11629, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_66 :
    pcp109_odBoxOk 2
      ⟨11629, 12141, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_67 :
    pcp109_odBoxOk 2
      ⟨12141, 12653, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_68 :
    pcp109_odBoxOk 2
      ⟨12653, 13165, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_69 :
    pcp109_odBoxOk 2
      ⟨13165, 13677, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_70 :
    pcp109_odBoxOk 2
      ⟨13677, 14189, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_71 :
    pcp109_odBoxOk 2
      ⟨14189, 14701, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_72 :
    pcp109_odBoxOk 2
      ⟨14701, 15213, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_73 :
    pcp109_odBoxOk 2
      ⟨15213, 16237, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_74 :
    pcp109_odBoxOk 2
      ⟨16237, 17261, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_75 :
    pcp109_odBoxOk 2
      ⟨17261, 18285, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_76 :
    pcp109_odBoxOk 2
      ⟨18285, 19309, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_77 :
    pcp109_odBoxOk 2
      ⟨19309, 20333, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_78 :
    pcp109_odBoxOk 2
      ⟨20333, 21357, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_79 :
    pcp109_odBoxOk 2
      ⟨21357, 22381, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_80 :
    pcp109_odBoxOk 2
      ⟨22381, 23405, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_81 :
    pcp109_odBoxOk 2
      ⟨23405, 24429, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_82 :
    pcp109_odBoxOk 2
      ⟨24429, 26477, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_83 :
    pcp109_odBoxOk 2
      ⟨26477, 28525, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_84 :
    pcp109_odBoxOk 2
      ⟨28525, 30573, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_85 :
    pcp109_odBoxOk 2
      ⟨30573, 32621, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_86 :
    pcp109_odBoxOk 2
      ⟨32621, 34669, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_87 :
    pcp109_odBoxOk 2
      ⟨34669, 36717, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_88 :
    pcp109_odBoxOk 2
      ⟨36717, 38765, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_89 :
    pcp109_odBoxOk 2
      ⟨38765, 40813, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_90 :
    pcp109_odBoxOk 2
      ⟨40813, 42861, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_91 :
    pcp109_odBoxOk 2
      ⟨42861, 46957, 1024, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od2_s1_92 :
    pcp109_odBoxOk 2
      ⟨46957, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp109_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨3503, 3505, 1024, 51, 13, 1, true⟩, ⟨3505, 3509, 1024, 51, 13, 1, true⟩,
   ⟨3509, 3517, 1024, 45, 13, 1, true⟩, ⟨3517, 3533, 1024, 45, 13, 1, true⟩,
   ⟨3533, 3565, 1024, 45, 13, 1, true⟩, ⟨3565, 3629, 1024, 45, 17, 4, true⟩,
   ⟨3629, 3661, 1024, 45, 11, 1, false⟩, ⟨3661, 3693, 1024, 45, 11, 1, false⟩,
   ⟨3693, 3725, 1024, 45, 11, 1, false⟩, ⟨3725, 3789, 1024, 45, 13, 1, false⟩,
   ⟨3789, 3853, 1024, 45, 11, 1, false⟩, ⟨3853, 3917, 1024, 45, 11, 1, false⟩,
   ⟨3917, 3981, 1024, 45, 10, 1, false⟩, ⟨3981, 4045, 1024, 45, 10, 1, false⟩,
   ⟨4045, 4109, 1024, 45, 10, 1, false⟩, ⟨4109, 4173, 1024, 44, 10, 1, false⟩,
   ⟨4173, 4237, 1024, 44, 10, 1, false⟩, ⟨4237, 4301, 1024, 44, 10, 1, false⟩,
   ⟨4301, 4365, 1024, 44, 10, 1, false⟩, ⟨4365, 4429, 1024, 44, 10, 1, false⟩,
   ⟨4429, 4493, 1024, 44, 10, 1, false⟩, ⟨4493, 4557, 1024, 44, 10, 1, false⟩,
   ⟨4557, 4621, 1024, 44, 10, 1, false⟩, ⟨4621, 4685, 1024, 44, 10, 1, false⟩,
   ⟨4685, 4749, 1024, 44, 10, 1, false⟩, ⟨4749, 4813, 1024, 44, 10, 1, false⟩,
   ⟨4813, 4877, 1024, 44, 11, 1, false⟩, ⟨4877, 4941, 1024, 44, 11, 1, false⟩,
   ⟨4941, 5005, 1024, 44, 11, 1, false⟩, ⟨5005, 5069, 1024, 44, 12, 1, false⟩,
   ⟨5069, 5133, 1024, 44, 13, 1, false⟩, ⟨5133, 5165, 1024, 43, 11, 1, false⟩,
   ⟨5165, 5197, 1024, 43, 11, 1, false⟩, ⟨5197, 5229, 1024, 43, 11, 1, false⟩,
   ⟨5229, 5261, 1024, 43, 11, 1, false⟩, ⟨5261, 5293, 1024, 43, 11, 1, false⟩,
   ⟨5293, 5357, 1024, 43, 13, 1, false⟩, ⟨5357, 5421, 1024, 43, 12, 1, false⟩,
   ⟨5421, 5485, 1024, 43, 11, 1, false⟩, ⟨5485, 5549, 1024, 43, 10, 1, false⟩,
   ⟨5549, 5613, 1024, 43, 10, 1, false⟩, ⟨5613, 5677, 1024, 43, 9, 1, false⟩,
   ⟨5677, 5741, 1024, 43, 9, 1, false⟩, ⟨5741, 5869, 1024, 43, 11, 1, false⟩,
   ⟨5869, 5997, 1024, 43, 10, 1, false⟩, ⟨5997, 6125, 1024, 43, 9, 1, false⟩,
   ⟨6125, 6253, 1024, 43, 8, 1, false⟩, ⟨6253, 6381, 1024, 42, 8, 1, false⟩,
   ⟨6381, 6509, 1024, 42, 8, 1, false⟩, ⟨6509, 6637, 1024, 42, 7, 1, false⟩,
   ⟨6637, 6765, 1024, 42, 7, 1, false⟩, ⟨6765, 7021, 1024, 42, 9, 1, false⟩,
   ⟨7021, 7277, 1024, 42, 8, 1, false⟩, ⟨7277, 7533, 1024, 41, 7, 1, false⟩,
   ⟨7533, 7789, 1024, 41, 7, 1, false⟩, ⟨7789, 8045, 1024, 41, 7, 1, false⟩,
   ⟨8045, 8301, 1024, 41, 6, 1, false⟩, ⟨8301, 8557, 1024, 40, 6, 1, false⟩,
   ⟨8557, 8813, 1024, 40, 6, 1, false⟩, ⟨8813, 9069, 1024, 40, 5, 1, false⟩]
def pcp109_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨9069, 9325, 1024, 40, 5, 1, false⟩, ⟨9325, 9581, 1024, 39, 5, 1, false⟩,
   ⟨9581, 10093, 1024, 39, 7, 1, false⟩, ⟨10093, 10605, 1024, 39, 7, 1, false⟩,
   ⟨10605, 11117, 1024, 38, 6, 1, false⟩, ⟨11117, 11629, 1024, 38, 6, 1, false⟩,
   ⟨11629, 12141, 1024, 37, 5, 1, false⟩, ⟨12141, 12653, 1024, 37, 5, 1, false⟩,
   ⟨12653, 13165, 1024, 36, 5, 1, false⟩, ⟨13165, 13677, 1024, 36, 5, 1, false⟩,
   ⟨13677, 14189, 1024, 35, 5, 1, false⟩, ⟨14189, 14701, 1024, 35, 6, 0, false⟩,
   ⟨14701, 15213, 1024, 34, 5, 0, false⟩, ⟨15213, 16237, 1024, 34, 7, 1, false⟩,
   ⟨16237, 17261, 1024, 33, 6, 1, false⟩, ⟨17261, 18285, 1024, 32, 6, 0, false⟩,
   ⟨18285, 19309, 1024, 31, 5, 0, false⟩, ⟨19309, 20333, 1024, 30, 5, 0, false⟩,
   ⟨20333, 21357, 1024, 29, 5, 0, false⟩, ⟨21357, 22381, 1024, 28, 4, 0, false⟩,
   ⟨22381, 23405, 1024, 27, 4, 0, false⟩, ⟨23405, 24429, 1024, 26, 4, 0, false⟩,
   ⟨24429, 26477, 1024, 25, 7, 1, false⟩, ⟨26477, 28525, 1024, 23, 6, 0, false⟩,
   ⟨28525, 30573, 1024, 21, 5, 0, false⟩, ⟨30573, 32621, 1024, 19, 5, 0, false⟩,
   ⟨32621, 34669, 1024, 17, 5, 0, false⟩, ⟨34669, 36717, 1024, 15, 4, 0, false⟩,
   ⟨36717, 38765, 1024, 13, 4, 0, false⟩, ⟨38765, 40813, 1024, 11, 4, 0, false⟩,
   ⟨40813, 42861, 1024, 9, 4, 0, false⟩, ⟨42861, 46957, 1024, 7, 6, 0, false⟩,
   ⟨46957, 49152, 1024, 3, 3, 0, false⟩]
def pcp109_od2_s1_boxes : List OddFastBox :=
  pcp109_od2_s1_boxes_c0 ++ pcp109_od2_s1_boxes_c1
private theorem pcp109_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 2 48 1 49152 1024
      9069 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 2 48 1 49152 1024
      3503 1024 (pcp109_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_59 <|
  hr
private theorem pcp109_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 2 48 1 49152 1024
      9069 1024 pcp109_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od2_s1_92 <|
  checkOddSegFast_nil (by decide)
theorem pcp109_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 2 48 1 49152 1024
      3503 1024 pcp109_od2_s1_boxes = true :=
  pcp109_od2_s1_ok_s0 <|
  pcp109_od2_s1_ok_last

theorem pcp109_od2_s1 :
    OnRect 2585 2592 6090 6135 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp109_alpha 48 1 2
        3503 1024 49152 1024) :=
  pcp109_oddSeg 2 3503 1024 (by decide) 49152 1024 (by decide)
    pcp109_od2_s1_boxes rfl pcp109_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
