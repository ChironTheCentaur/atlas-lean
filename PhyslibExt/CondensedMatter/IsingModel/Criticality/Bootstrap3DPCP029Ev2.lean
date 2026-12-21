/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_ev4_s0_0 :
    pcp029_evBoxOk 4
      ⟨321, 323, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_1 :
    pcp029_evBoxOk 4
      ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_2 :
    pcp029_evBoxOk 4
      ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_3 :
    pcp029_evBoxOk 4
      ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_4 :
    pcp029_evBoxOk 4
      ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_5 :
    pcp029_evBoxOk 4
      ⟨331, 333, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_6 :
    pcp029_evBoxOk 4
      ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_7 :
    pcp029_evBoxOk 4
      ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_8 :
    pcp029_evBoxOk 4
      ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_9 :
    pcp029_evBoxOk 4
      ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_10 :
    pcp029_evBoxOk 4
      ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_11 :
    pcp029_evBoxOk 4
      ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_12 :
    pcp029_evBoxOk 4
      ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_13 :
    pcp029_evBoxOk 4
      ⟨340, 341, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_14 :
    pcp029_evBoxOk 4
      ⟨682, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_15 :
    pcp029_evBoxOk 4
      ⟨683, 684, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_16 :
    pcp029_evBoxOk 4
      ⟨684, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_17 :
    pcp029_evBoxOk 4
      ⟨685, 686, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_18 :
    pcp029_evBoxOk 4
      ⟨686, 687, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_19 :
    pcp029_evBoxOk 4
      ⟨687, 688, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_20 :
    pcp029_evBoxOk 4
      ⟨688, 689, 128, 22, 10, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_21 :
    pcp029_evBoxOk 4
      ⟨1378, 1379, 256, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_22 :
    pcp029_evBoxOk 4
      ⟨1379, 1380, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_23 :
    pcp029_evBoxOk 4
      ⟨1380, 1381, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_24 :
    pcp029_evBoxOk 4
      ⟨1381, 1382, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_25 :
    pcp029_evBoxOk 4
      ⟨2764, 2765, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_26 :
    pcp029_evBoxOk 4
      ⟨2765, 2766, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s0_27 :
    pcp029_evBoxOk 4
      ⟨5532, 5533, 1024, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp029_ev4_s0_boxes : List EvenFastBox :=
  [⟨321, 323, 64, 22, 7, 1⟩, ⟨323, 325, 64, 22, 6, 1⟩, ⟨325, 327, 64, 22, 6, 1⟩,
   ⟨327, 329, 64, 22, 6, 1⟩, ⟨329, 331, 64, 22, 6, 1⟩, ⟨331, 333, 64, 22, 7, 2⟩,
   ⟨333, 334, 64, 22, 6, 1⟩, ⟨334, 335, 64, 22, 6, 1⟩, ⟨335, 336, 64, 22, 6, 1⟩,
   ⟨336, 337, 64, 22, 6, 1⟩, ⟨337, 338, 64, 22, 6, 1⟩, ⟨338, 339, 64, 22, 7, 1⟩,
   ⟨339, 340, 64, 22, 7, 1⟩, ⟨340, 341, 64, 22, 7, 2⟩, ⟨682, 683, 128, 22, 7, 1⟩,
   ⟨683, 684, 128, 22, 7, 1⟩, ⟨684, 685, 128, 22, 7, 1⟩, ⟨685, 686, 128, 22, 7, 1⟩,
   ⟨686, 687, 128, 22, 8, 1⟩, ⟨687, 688, 128, 22, 7, 2⟩, ⟨688, 689, 128, 22, 10, 2⟩,
   ⟨1378, 1379, 256, 26, 8, 1⟩, ⟨1379, 1380, 256, 26, 7, 2⟩, ⟨1380, 1381, 256, 26, 8, 2⟩,
   ⟨1381, 1382, 256, 26, 8, 2⟩, ⟨2764, 2765, 512, 26, 8, 2⟩, ⟨2765, 2766, 512, 26, 8, 2⟩,
   ⟨5532, 5533, 1024, 26, 9, 2⟩]
theorem pcp029_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 5533 1024 321 64 pcp029_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s0_27 <|
  checkEvenSegFast_nil (by decide)

theorem pcp029_ev4_s0 :
    OnRect 2060 2068 5465 5490 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 4
        321 64 5533 1024) :=
  pcp029_evenSeg 4 321 64 (by decide) 5533 1024 (by decide)
    pcp029_ev4_s0_boxes rfl pcp029_ev4_s0_ok

theorem pcp029_ev4_s1_0 :
    pcp029_evBoxOk 4
      ⟨5565, 5567, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_1 :
    pcp029_evBoxOk 4
      ⟨5567, 5571, 1024, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_2 :
    pcp029_evBoxOk 4
      ⟨5571, 5575, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_3 :
    pcp029_evBoxOk 4
      ⟨5575, 5579, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_4 :
    pcp029_evBoxOk 4
      ⟨5579, 5587, 1024, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_5 :
    pcp029_evBoxOk 4
      ⟨5587, 5595, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_6 :
    pcp029_evBoxOk 4
      ⟨5595, 5603, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_7 :
    pcp029_evBoxOk 4
      ⟨5603, 5611, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_8 :
    pcp029_evBoxOk 4
      ⟨5611, 5619, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_9 :
    pcp029_evBoxOk 4
      ⟨5619, 5627, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_10 :
    pcp029_evBoxOk 4
      ⟨5627, 5635, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_11 :
    pcp029_evBoxOk 4
      ⟨5635, 5643, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_12 :
    pcp029_evBoxOk 4
      ⟨5643, 5659, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_13 :
    pcp029_evBoxOk 4
      ⟨5659, 5675, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_14 :
    pcp029_evBoxOk 4
      ⟨5675, 5691, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_15 :
    pcp029_evBoxOk 4
      ⟨5691, 5707, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_16 :
    pcp029_evBoxOk 4
      ⟨5707, 5723, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_17 :
    pcp029_evBoxOk 4
      ⟨5723, 5739, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_18 :
    pcp029_evBoxOk 4
      ⟨5739, 5755, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_19 :
    pcp029_evBoxOk 4
      ⟨5755, 5771, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_20 :
    pcp029_evBoxOk 4
      ⟨5771, 5787, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_21 :
    pcp029_evBoxOk 4
      ⟨5787, 5803, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_22 :
    pcp029_evBoxOk 4
      ⟨5803, 5819, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_23 :
    pcp029_evBoxOk 4
      ⟨5819, 5835, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_24 :
    pcp029_evBoxOk 4
      ⟨5835, 5851, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_25 :
    pcp029_evBoxOk 4
      ⟨5851, 5867, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_26 :
    pcp029_evBoxOk 4
      ⟨5867, 5899, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_27 :
    pcp029_evBoxOk 4
      ⟨5899, 5931, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_28 :
    pcp029_evBoxOk 4
      ⟨5931, 5963, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_29 :
    pcp029_evBoxOk 4
      ⟨5963, 5995, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_30 :
    pcp029_evBoxOk 4
      ⟨5995, 6027, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_31 :
    pcp029_evBoxOk 4
      ⟨6027, 6059, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_32 :
    pcp029_evBoxOk 4
      ⟨6059, 6091, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_33 :
    pcp029_evBoxOk 4
      ⟨6091, 6123, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_34 :
    pcp029_evBoxOk 4
      ⟨6123, 6155, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_35 :
    pcp029_evBoxOk 4
      ⟨6155, 6187, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_36 :
    pcp029_evBoxOk 4
      ⟨6187, 6219, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_37 :
    pcp029_evBoxOk 4
      ⟨6219, 6251, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_38 :
    pcp029_evBoxOk 4
      ⟨6251, 6283, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_39 :
    pcp029_evBoxOk 4
      ⟨6283, 6315, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_40 :
    pcp029_evBoxOk 4
      ⟨6315, 6347, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_41 :
    pcp029_evBoxOk 4
      ⟨6347, 6379, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_42 :
    pcp029_evBoxOk 4
      ⟨6379, 6411, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_43 :
    pcp029_evBoxOk 4
      ⟨6411, 6443, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_44 :
    pcp029_evBoxOk 4
      ⟨6443, 6475, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_45 :
    pcp029_evBoxOk 4
      ⟨6475, 6507, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_46 :
    pcp029_evBoxOk 4
      ⟨6507, 6539, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_47 :
    pcp029_evBoxOk 4
      ⟨6539, 6571, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_48 :
    pcp029_evBoxOk 4
      ⟨6571, 6603, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_49 :
    pcp029_evBoxOk 4
      ⟨6603, 6635, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_50 :
    pcp029_evBoxOk 4
      ⟨6635, 6667, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_51 :
    pcp029_evBoxOk 4
      ⟨6667, 6699, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_52 :
    pcp029_evBoxOk 4
      ⟨6699, 6731, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_53 :
    pcp029_evBoxOk 4
      ⟨6731, 6763, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_54 :
    pcp029_evBoxOk 4
      ⟨6763, 6779, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_55 :
    pcp029_evBoxOk 4
      ⟨6779, 6795, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_56 :
    pcp029_evBoxOk 4
      ⟨6795, 6811, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_57 :
    pcp029_evBoxOk 4
      ⟨6811, 6827, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_58 :
    pcp029_evBoxOk 4
      ⟨6827, 6843, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_59 :
    pcp029_evBoxOk 4
      ⟨6843, 6859, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_60 :
    pcp029_evBoxOk 4
      ⟨6859, 6875, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_61 :
    pcp029_evBoxOk 4
      ⟨6875, 6891, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_62 :
    pcp029_evBoxOk 4
      ⟨6891, 6907, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_63 :
    pcp029_evBoxOk 4
      ⟨6907, 6923, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_64 :
    pcp029_evBoxOk 4
      ⟨6923, 6939, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_65 :
    pcp029_evBoxOk 4
      ⟨6939, 6955, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_66 :
    pcp029_evBoxOk 4
      ⟨6955, 6971, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_67 :
    pcp029_evBoxOk 4
      ⟨6971, 6987, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_68 :
    pcp029_evBoxOk 4
      ⟨6987, 7003, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_69 :
    pcp029_evBoxOk 4
      ⟨7003, 7019, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_70 :
    pcp029_evBoxOk 4
      ⟨7019, 7035, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_71 :
    pcp029_evBoxOk 4
      ⟨7035, 7051, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_72 :
    pcp029_evBoxOk 4
      ⟨7051, 7067, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_73 :
    pcp029_evBoxOk 4
      ⟨7067, 7083, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_74 :
    pcp029_evBoxOk 4
      ⟨7083, 7099, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_75 :
    pcp029_evBoxOk 4
      ⟨7099, 7115, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_76 :
    pcp029_evBoxOk 4
      ⟨7115, 7131, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_77 :
    pcp029_evBoxOk 4
      ⟨7131, 7147, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_78 :
    pcp029_evBoxOk 4
      ⟨7147, 7163, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_79 :
    pcp029_evBoxOk 4
      ⟨7163, 7179, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_80 :
    pcp029_evBoxOk 4
      ⟨7179, 7195, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_81 :
    pcp029_evBoxOk 4
      ⟨7195, 7211, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_82 :
    pcp029_evBoxOk 4
      ⟨7211, 7227, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_83 :
    pcp029_evBoxOk 4
      ⟨7227, 7243, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_84 :
    pcp029_evBoxOk 4
      ⟨7243, 7259, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_85 :
    pcp029_evBoxOk 4
      ⟨7259, 7275, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_86 :
    pcp029_evBoxOk 4
      ⟨7275, 7291, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_87 :
    pcp029_evBoxOk 4
      ⟨7291, 7307, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_88 :
    pcp029_evBoxOk 4
      ⟨7307, 7323, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_89 :
    pcp029_evBoxOk 4
      ⟨7323, 7339, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_90 :
    pcp029_evBoxOk 4
      ⟨7339, 7355, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_91 :
    pcp029_evBoxOk 4
      ⟨7355, 7371, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_92 :
    pcp029_evBoxOk 4
      ⟨7371, 7387, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_93 :
    pcp029_evBoxOk 4
      ⟨7387, 7403, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_94 :
    pcp029_evBoxOk 4
      ⟨7403, 7419, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_95 :
    pcp029_evBoxOk 4
      ⟨7419, 7435, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_96 :
    pcp029_evBoxOk 4
      ⟨7435, 7451, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_97 :
    pcp029_evBoxOk 4
      ⟨7451, 7467, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_98 :
    pcp029_evBoxOk 4
      ⟨7467, 7483, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_99 :
    pcp029_evBoxOk 4
      ⟨7483, 7499, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_100 :
    pcp029_evBoxOk 4
      ⟨7499, 7515, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_101 :
    pcp029_evBoxOk 4
      ⟨7515, 7523, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_102 :
    pcp029_evBoxOk 4
      ⟨7523, 7531, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_103 :
    pcp029_evBoxOk 4
      ⟨7531, 7539, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_104 :
    pcp029_evBoxOk 4
      ⟨7539, 7547, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_105 :
    pcp029_evBoxOk 4
      ⟨7547, 7555, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_106 :
    pcp029_evBoxOk 4
      ⟨7555, 7563, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_107 :
    pcp029_evBoxOk 4
      ⟨7563, 7571, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_108 :
    pcp029_evBoxOk 4
      ⟨7571, 7579, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_109 :
    pcp029_evBoxOk 4
      ⟨7579, 7587, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_110 :
    pcp029_evBoxOk 4
      ⟨7587, 7595, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_111 :
    pcp029_evBoxOk 4
      ⟨7595, 7603, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_112 :
    pcp029_evBoxOk 4
      ⟨7603, 7611, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_113 :
    pcp029_evBoxOk 4
      ⟨7611, 7619, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_114 :
    pcp029_evBoxOk 4
      ⟨7619, 7627, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_115 :
    pcp029_evBoxOk 4
      ⟨7627, 7635, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_116 :
    pcp029_evBoxOk 4
      ⟨7635, 7643, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_117 :
    pcp029_evBoxOk 4
      ⟨7643, 7651, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_118 :
    pcp029_evBoxOk 4
      ⟨7651, 7659, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_119 :
    pcp029_evBoxOk 4
      ⟨7659, 7667, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_120 :
    pcp029_evBoxOk 4
      ⟨7667, 7675, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_121 :
    pcp029_evBoxOk 4
      ⟨7675, 7683, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_122 :
    pcp029_evBoxOk 4
      ⟨7683, 7691, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_123 :
    pcp029_evBoxOk 4
      ⟨7691, 7699, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_124 :
    pcp029_evBoxOk 4
      ⟨7699, 7707, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_125 :
    pcp029_evBoxOk 4
      ⟨7707, 7715, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_126 :
    pcp029_evBoxOk 4
      ⟨7715, 7723, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_127 :
    pcp029_evBoxOk 4
      ⟨7723, 7731, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_128 :
    pcp029_evBoxOk 4
      ⟨7731, 7739, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_129 :
    pcp029_evBoxOk 4
      ⟨7739, 7747, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_130 :
    pcp029_evBoxOk 4
      ⟨7747, 7755, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_131 :
    pcp029_evBoxOk 4
      ⟨7755, 7763, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_132 :
    pcp029_evBoxOk 4
      ⟨7763, 7771, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_133 :
    pcp029_evBoxOk 4
      ⟨7771, 7779, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_134 :
    pcp029_evBoxOk 4
      ⟨7779, 7787, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_135 :
    pcp029_evBoxOk 4
      ⟨7787, 7795, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_136 :
    pcp029_evBoxOk 4
      ⟨7795, 7803, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_137 :
    pcp029_evBoxOk 4
      ⟨7803, 7811, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_138 :
    pcp029_evBoxOk 4
      ⟨7811, 7819, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_139 :
    pcp029_evBoxOk 4
      ⟨7819, 7827, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_140 :
    pcp029_evBoxOk 4
      ⟨7827, 7835, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_141 :
    pcp029_evBoxOk 4
      ⟨7835, 7843, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_142 :
    pcp029_evBoxOk 4
      ⟨7843, 7851, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_143 :
    pcp029_evBoxOk 4
      ⟨7851, 7859, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_144 :
    pcp029_evBoxOk 4
      ⟨7859, 7867, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_145 :
    pcp029_evBoxOk 4
      ⟨7867, 7875, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_146 :
    pcp029_evBoxOk 4
      ⟨7875, 7883, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_147 :
    pcp029_evBoxOk 4
      ⟨7883, 7891, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_148 :
    pcp029_evBoxOk 4
      ⟨7891, 7899, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_149 :
    pcp029_evBoxOk 4
      ⟨7899, 7907, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_150 :
    pcp029_evBoxOk 4
      ⟨7907, 7915, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_151 :
    pcp029_evBoxOk 4
      ⟨7915, 7923, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_152 :
    pcp029_evBoxOk 4
      ⟨7923, 7931, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_153 :
    pcp029_evBoxOk 4
      ⟨7931, 7939, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_154 :
    pcp029_evBoxOk 4
      ⟨7939, 7947, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_155 :
    pcp029_evBoxOk 4
      ⟨7947, 7955, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_156 :
    pcp029_evBoxOk 4
      ⟨7955, 7963, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_157 :
    pcp029_evBoxOk 4
      ⟨7963, 7971, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_158 :
    pcp029_evBoxOk 4
      ⟨7971, 7987, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_159 :
    pcp029_evBoxOk 4
      ⟨7987, 8003, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_160 :
    pcp029_evBoxOk 4
      ⟨8003, 8019, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_161 :
    pcp029_evBoxOk 4
      ⟨8019, 8035, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_162 :
    pcp029_evBoxOk 4
      ⟨8035, 8051, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_163 :
    pcp029_evBoxOk 4
      ⟨8051, 8067, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_164 :
    pcp029_evBoxOk 4
      ⟨8067, 8083, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_165 :
    pcp029_evBoxOk 4
      ⟨8083, 8099, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_166 :
    pcp029_evBoxOk 4
      ⟨8099, 8115, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_167 :
    pcp029_evBoxOk 4
      ⟨8115, 8131, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_168 :
    pcp029_evBoxOk 4
      ⟨8131, 8147, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_169 :
    pcp029_evBoxOk 4
      ⟨8147, 8163, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_170 :
    pcp029_evBoxOk 4
      ⟨8163, 8179, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_171 :
    pcp029_evBoxOk 4
      ⟨8179, 8195, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_172 :
    pcp029_evBoxOk 4
      ⟨8195, 8211, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_173 :
    pcp029_evBoxOk 4
      ⟨8211, 8227, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_174 :
    pcp029_evBoxOk 4
      ⟨8227, 8243, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_175 :
    pcp029_evBoxOk 4
      ⟨8243, 8259, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_176 :
    pcp029_evBoxOk 4
      ⟨8259, 8275, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_177 :
    pcp029_evBoxOk 4
      ⟨8275, 8291, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_178 :
    pcp029_evBoxOk 4
      ⟨8291, 8307, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_179 :
    pcp029_evBoxOk 4
      ⟨8307, 8323, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_180 :
    pcp029_evBoxOk 4
      ⟨8323, 8339, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_181 :
    pcp029_evBoxOk 4
      ⟨8339, 8355, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_182 :
    pcp029_evBoxOk 4
      ⟨8355, 8371, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_183 :
    pcp029_evBoxOk 4
      ⟨8371, 8387, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_184 :
    pcp029_evBoxOk 4
      ⟨8387, 8403, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_185 :
    pcp029_evBoxOk 4
      ⟨8403, 8419, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_186 :
    pcp029_evBoxOk 4
      ⟨8419, 8435, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_187 :
    pcp029_evBoxOk 4
      ⟨8435, 8451, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_188 :
    pcp029_evBoxOk 4
      ⟨8451, 8467, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_189 :
    pcp029_evBoxOk 4
      ⟨8467, 8483, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_190 :
    pcp029_evBoxOk 4
      ⟨8483, 8499, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_191 :
    pcp029_evBoxOk 4
      ⟨8499, 8515, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_192 :
    pcp029_evBoxOk 4
      ⟨8515, 8531, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_193 :
    pcp029_evBoxOk 4
      ⟨8531, 8547, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_194 :
    pcp029_evBoxOk 4
      ⟨8547, 8563, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_195 :
    pcp029_evBoxOk 4
      ⟨8563, 8579, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_196 :
    pcp029_evBoxOk 4
      ⟨8579, 8595, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_197 :
    pcp029_evBoxOk 4
      ⟨8595, 8611, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_198 :
    pcp029_evBoxOk 4
      ⟨8611, 8627, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_199 :
    pcp029_evBoxOk 4
      ⟨8627, 8643, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_200 :
    pcp029_evBoxOk 4
      ⟨8643, 8659, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_201 :
    pcp029_evBoxOk 4
      ⟨8659, 8675, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_202 :
    pcp029_evBoxOk 4
      ⟨8675, 8691, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_203 :
    pcp029_evBoxOk 4
      ⟨8691, 8707, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_204 :
    pcp029_evBoxOk 4
      ⟨8707, 8723, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_205 :
    pcp029_evBoxOk 4
      ⟨8723, 8739, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_206 :
    pcp029_evBoxOk 4
      ⟨8739, 8755, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_207 :
    pcp029_evBoxOk 4
      ⟨8755, 8771, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_208 :
    pcp029_evBoxOk 4
      ⟨8771, 8787, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_209 :
    pcp029_evBoxOk 4
      ⟨8787, 8803, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_210 :
    pcp029_evBoxOk 4
      ⟨8803, 8819, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_211 :
    pcp029_evBoxOk 4
      ⟨8819, 8835, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_212 :
    pcp029_evBoxOk 4
      ⟨8835, 8851, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_213 :
    pcp029_evBoxOk 4
      ⟨8851, 8867, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_214 :
    pcp029_evBoxOk 4
      ⟨8867, 8883, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_215 :
    pcp029_evBoxOk 4
      ⟨8883, 8899, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_216 :
    pcp029_evBoxOk 4
      ⟨8899, 8915, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_217 :
    pcp029_evBoxOk 4
      ⟨8915, 8931, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_218 :
    pcp029_evBoxOk 4
      ⟨8931, 8947, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_219 :
    pcp029_evBoxOk 4
      ⟨8947, 8963, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_220 :
    pcp029_evBoxOk 4
      ⟨8963, 8979, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_221 :
    pcp029_evBoxOk 4
      ⟨8979, 8995, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_222 :
    pcp029_evBoxOk 4
      ⟨8995, 9011, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_223 :
    pcp029_evBoxOk 4
      ⟨9011, 9027, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_224 :
    pcp029_evBoxOk 4
      ⟨9027, 9043, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_225 :
    pcp029_evBoxOk 4
      ⟨9043, 9059, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_226 :
    pcp029_evBoxOk 4
      ⟨9059, 9075, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_227 :
    pcp029_evBoxOk 4
      ⟨9075, 9091, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_228 :
    pcp029_evBoxOk 4
      ⟨9091, 9107, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_229 :
    pcp029_evBoxOk 4
      ⟨9107, 9123, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_230 :
    pcp029_evBoxOk 4
      ⟨9123, 9139, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_231 :
    pcp029_evBoxOk 4
      ⟨9139, 9155, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_232 :
    pcp029_evBoxOk 4
      ⟨9155, 9171, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_233 :
    pcp029_evBoxOk 4
      ⟨9171, 9187, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_234 :
    pcp029_evBoxOk 4
      ⟨9187, 9203, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_235 :
    pcp029_evBoxOk 4
      ⟨9203, 9219, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_236 :
    pcp029_evBoxOk 4
      ⟨9219, 9235, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_237 :
    pcp029_evBoxOk 4
      ⟨9235, 9251, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_238 :
    pcp029_evBoxOk 4
      ⟨9251, 9267, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_239 :
    pcp029_evBoxOk 4
      ⟨9267, 9283, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_240 :
    pcp029_evBoxOk 4
      ⟨9283, 9299, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_241 :
    pcp029_evBoxOk 4
      ⟨9299, 9315, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_242 :
    pcp029_evBoxOk 4
      ⟨9315, 9331, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_243 :
    pcp029_evBoxOk 4
      ⟨9331, 9347, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_244 :
    pcp029_evBoxOk 4
      ⟨9347, 9363, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_245 :
    pcp029_evBoxOk 4
      ⟨9363, 9379, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_246 :
    pcp029_evBoxOk 4
      ⟨9379, 9395, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_247 :
    pcp029_evBoxOk 4
      ⟨9395, 9411, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_248 :
    pcp029_evBoxOk 4
      ⟨9411, 9427, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_249 :
    pcp029_evBoxOk 4
      ⟨9427, 9443, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_250 :
    pcp029_evBoxOk 4
      ⟨9443, 9459, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_251 :
    pcp029_evBoxOk 4
      ⟨9459, 9475, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_252 :
    pcp029_evBoxOk 4
      ⟨9475, 9491, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_253 :
    pcp029_evBoxOk 4
      ⟨9491, 9507, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_254 :
    pcp029_evBoxOk 4
      ⟨9507, 9523, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_255 :
    pcp029_evBoxOk 4
      ⟨9523, 9539, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_256 :
    pcp029_evBoxOk 4
      ⟨9539, 9555, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_257 :
    pcp029_evBoxOk 4
      ⟨9555, 9571, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_258 :
    pcp029_evBoxOk 4
      ⟨9571, 9587, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_259 :
    pcp029_evBoxOk 4
      ⟨9587, 9603, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_260 :
    pcp029_evBoxOk 4
      ⟨9603, 9619, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_261 :
    pcp029_evBoxOk 4
      ⟨9619, 9635, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_262 :
    pcp029_evBoxOk 4
      ⟨9635, 9651, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_263 :
    pcp029_evBoxOk 4
      ⟨9651, 9667, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_264 :
    pcp029_evBoxOk 4
      ⟨9667, 9683, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_265 :
    pcp029_evBoxOk 4
      ⟨9683, 9699, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_266 :
    pcp029_evBoxOk 4
      ⟨9699, 9715, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_267 :
    pcp029_evBoxOk 4
      ⟨9715, 9731, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_268 :
    pcp029_evBoxOk 4
      ⟨9731, 9747, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_269 :
    pcp029_evBoxOk 4
      ⟨9747, 9763, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_270 :
    pcp029_evBoxOk 4
      ⟨9763, 9779, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_271 :
    pcp029_evBoxOk 4
      ⟨9779, 9795, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_272 :
    pcp029_evBoxOk 4
      ⟨9795, 9811, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_273 :
    pcp029_evBoxOk 4
      ⟨9811, 9827, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_274 :
    pcp029_evBoxOk 4
      ⟨9827, 9843, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_275 :
    pcp029_evBoxOk 4
      ⟨9843, 9859, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_276 :
    pcp029_evBoxOk 4
      ⟨9859, 9875, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_277 :
    pcp029_evBoxOk 4
      ⟨9875, 9891, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_278 :
    pcp029_evBoxOk 4
      ⟨9891, 9907, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_279 :
    pcp029_evBoxOk 4
      ⟨9907, 9923, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_280 :
    pcp029_evBoxOk 4
      ⟨9923, 9939, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_281 :
    pcp029_evBoxOk 4
      ⟨9939, 9955, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_282 :
    pcp029_evBoxOk 4
      ⟨9955, 9971, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_283 :
    pcp029_evBoxOk 4
      ⟨9971, 9987, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_284 :
    pcp029_evBoxOk 4
      ⟨9987, 10003, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_285 :
    pcp029_evBoxOk 4
      ⟨10003, 10019, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_286 :
    pcp029_evBoxOk 4
      ⟨10019, 10035, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_287 :
    pcp029_evBoxOk 4
      ⟨10035, 10051, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_288 :
    pcp029_evBoxOk 4
      ⟨10051, 10067, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_289 :
    pcp029_evBoxOk 4
      ⟨10067, 10083, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_290 :
    pcp029_evBoxOk 4
      ⟨10083, 10099, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_291 :
    pcp029_evBoxOk 4
      ⟨10099, 10115, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_292 :
    pcp029_evBoxOk 4
      ⟨10115, 10131, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_293 :
    pcp029_evBoxOk 4
      ⟨10131, 10147, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_294 :
    pcp029_evBoxOk 4
      ⟨10147, 10163, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_295 :
    pcp029_evBoxOk 4
      ⟨10163, 10179, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_296 :
    pcp029_evBoxOk 4
      ⟨10179, 10195, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_297 :
    pcp029_evBoxOk 4
      ⟨10195, 10211, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_298 :
    pcp029_evBoxOk 4
      ⟨10211, 10227, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_299 :
    pcp029_evBoxOk 4
      ⟨10227, 10243, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_300 :
    pcp029_evBoxOk 4
      ⟨10243, 10259, 1024, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_301 :
    pcp029_evBoxOk 4
      ⟨10259, 10275, 1024, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_302 :
    pcp029_evBoxOk 4
      ⟨10275, 10291, 1024, 19, 8, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_303 :
    pcp029_evBoxOk 4
      ⟨10291, 10299, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_304 :
    pcp029_evBoxOk 4
      ⟨10299, 10307, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_305 :
    pcp029_evBoxOk 4
      ⟨10307, 10315, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_306 :
    pcp029_evBoxOk 4
      ⟨10315, 10323, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_307 :
    pcp029_evBoxOk 4
      ⟨10323, 10331, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_308 :
    pcp029_evBoxOk 4
      ⟨10331, 10339, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_309 :
    pcp029_evBoxOk 4
      ⟨10339, 10347, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_310 :
    pcp029_evBoxOk 4
      ⟨10347, 10355, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_311 :
    pcp029_evBoxOk 4
      ⟨10355, 10363, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_312 :
    pcp029_evBoxOk 4
      ⟨10363, 10371, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_313 :
    pcp029_evBoxOk 4
      ⟨10371, 10379, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_314 :
    pcp029_evBoxOk 4
      ⟨10379, 10387, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_315 :
    pcp029_evBoxOk 4
      ⟨10387, 10395, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_316 :
    pcp029_evBoxOk 4
      ⟨10395, 10403, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_317 :
    pcp029_evBoxOk 4
      ⟨10403, 10411, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_318 :
    pcp029_evBoxOk 4
      ⟨10411, 10419, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_319 :
    pcp029_evBoxOk 4
      ⟨10419, 10427, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_320 :
    pcp029_evBoxOk 4
      ⟨10427, 10435, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_321 :
    pcp029_evBoxOk 4
      ⟨10435, 10443, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_322 :
    pcp029_evBoxOk 4
      ⟨10443, 10451, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_323 :
    pcp029_evBoxOk 4
      ⟨10451, 10459, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_324 :
    pcp029_evBoxOk 4
      ⟨10459, 10467, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_325 :
    pcp029_evBoxOk 4
      ⟨10467, 10475, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_326 :
    pcp029_evBoxOk 4
      ⟨10475, 10483, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_327 :
    pcp029_evBoxOk 4
      ⟨10483, 10491, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_328 :
    pcp029_evBoxOk 4
      ⟨10491, 10499, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_329 :
    pcp029_evBoxOk 4
      ⟨10499, 10507, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_330 :
    pcp029_evBoxOk 4
      ⟨10507, 10523, 1024, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_331 :
    pcp029_evBoxOk 4
      ⟨10523, 10539, 1024, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_332 :
    pcp029_evBoxOk 4
      ⟨10539, 10555, 1024, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_333 :
    pcp029_evBoxOk 4
      ⟨10555, 10571, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_334 :
    pcp029_evBoxOk 4
      ⟨10571, 10587, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_335 :
    pcp029_evBoxOk 4
      ⟨10587, 10603, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_336 :
    pcp029_evBoxOk 4
      ⟨10603, 10619, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_337 :
    pcp029_evBoxOk 4
      ⟨10619, 10635, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_338 :
    pcp029_evBoxOk 4
      ⟨10635, 10651, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_339 :
    pcp029_evBoxOk 4
      ⟨10651, 10667, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_340 :
    pcp029_evBoxOk 4
      ⟨10667, 10683, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_341 :
    pcp029_evBoxOk 4
      ⟨10683, 10699, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_342 :
    pcp029_evBoxOk 4
      ⟨10699, 10715, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_343 :
    pcp029_evBoxOk 4
      ⟨10715, 10731, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_344 :
    pcp029_evBoxOk 4
      ⟨10731, 10747, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_345 :
    pcp029_evBoxOk 4
      ⟨10747, 10763, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_346 :
    pcp029_evBoxOk 4
      ⟨10763, 10779, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_347 :
    pcp029_evBoxOk 4
      ⟨10779, 10795, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_348 :
    pcp029_evBoxOk 4
      ⟨10795, 10811, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_349 :
    pcp029_evBoxOk 4
      ⟨10811, 10827, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_350 :
    pcp029_evBoxOk 4
      ⟨10827, 10843, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_351 :
    pcp029_evBoxOk 4
      ⟨10843, 10859, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_352 :
    pcp029_evBoxOk 4
      ⟨10859, 10875, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_353 :
    pcp029_evBoxOk 4
      ⟨10875, 10891, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_354 :
    pcp029_evBoxOk 4
      ⟨10891, 10907, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_355 :
    pcp029_evBoxOk 4
      ⟨10907, 10923, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_356 :
    pcp029_evBoxOk 4
      ⟨10923, 10939, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_357 :
    pcp029_evBoxOk 4
      ⟨10939, 10971, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_358 :
    pcp029_evBoxOk 4
      ⟨10971, 11003, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_359 :
    pcp029_evBoxOk 4
      ⟨11003, 11035, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_360 :
    pcp029_evBoxOk 4
      ⟨11035, 11067, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_361 :
    pcp029_evBoxOk 4
      ⟨11067, 11099, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_362 :
    pcp029_evBoxOk 4
      ⟨11099, 11131, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_363 :
    pcp029_evBoxOk 4
      ⟨11131, 11163, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_364 :
    pcp029_evBoxOk 4
      ⟨11163, 11195, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_365 :
    pcp029_evBoxOk 4
      ⟨11195, 11227, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_366 :
    pcp029_evBoxOk 4
      ⟨11227, 11259, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_367 :
    pcp029_evBoxOk 4
      ⟨11259, 11291, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_368 :
    pcp029_evBoxOk 4
      ⟨11291, 11323, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_369 :
    pcp029_evBoxOk 4
      ⟨11323, 11355, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_370 :
    pcp029_evBoxOk 4
      ⟨11355, 11387, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_371 :
    pcp029_evBoxOk 4
      ⟨11387, 11419, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_372 :
    pcp029_evBoxOk 4
      ⟨11419, 11451, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_373 :
    pcp029_evBoxOk 4
      ⟨11451, 11483, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_374 :
    pcp029_evBoxOk 4
      ⟨11483, 11515, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_375 :
    pcp029_evBoxOk 4
      ⟨11515, 11547, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_376 :
    pcp029_evBoxOk 4
      ⟨11547, 11579, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_377 :
    pcp029_evBoxOk 4
      ⟨11579, 11611, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_378 :
    pcp029_evBoxOk 4
      ⟨11611, 11643, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_379 :
    pcp029_evBoxOk 4
      ⟨11643, 11707, 1024, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_380 :
    pcp029_evBoxOk 4
      ⟨11707, 11771, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_381 :
    pcp029_evBoxOk 4
      ⟨11771, 11835, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_382 :
    pcp029_evBoxOk 4
      ⟨11835, 11899, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_383 :
    pcp029_evBoxOk 4
      ⟨11899, 11963, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_384 :
    pcp029_evBoxOk 4
      ⟨11963, 12027, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_385 :
    pcp029_evBoxOk 4
      ⟨12027, 12091, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_386 :
    pcp029_evBoxOk 4
      ⟨12091, 12155, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_387 :
    pcp029_evBoxOk 4
      ⟨12155, 12219, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_388 :
    pcp029_evBoxOk 4
      ⟨12219, 12283, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_389 :
    pcp029_evBoxOk 4
      ⟨12283, 12347, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_390 :
    pcp029_evBoxOk 4
      ⟨12347, 12411, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_391 :
    pcp029_evBoxOk 4
      ⟨12411, 12475, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_392 :
    pcp029_evBoxOk 4
      ⟨12475, 12539, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_393 :
    pcp029_evBoxOk 4
      ⟨12539, 12603, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_394 :
    pcp029_evBoxOk 4
      ⟨12603, 12667, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_395 :
    pcp029_evBoxOk 4
      ⟨12667, 12731, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_396 :
    pcp029_evBoxOk 4
      ⟨12731, 12795, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_397 :
    pcp029_evBoxOk 4
      ⟨12795, 12859, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_398 :
    pcp029_evBoxOk 4
      ⟨12859, 12923, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_399 :
    pcp029_evBoxOk 4
      ⟨12923, 12987, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_400 :
    pcp029_evBoxOk 4
      ⟨12987, 13051, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_401 :
    pcp029_evBoxOk 4
      ⟨13051, 13115, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_402 :
    pcp029_evBoxOk 4
      ⟨13115, 13243, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_403 :
    pcp029_evBoxOk 4
      ⟨13243, 13371, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_404 :
    pcp029_evBoxOk 4
      ⟨13371, 13499, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_405 :
    pcp029_evBoxOk 4
      ⟨13499, 13627, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_406 :
    pcp029_evBoxOk 4
      ⟨13627, 13755, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_407 :
    pcp029_evBoxOk 4
      ⟨13755, 13883, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_408 :
    pcp029_evBoxOk 4
      ⟨13883, 14011, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_409 :
    pcp029_evBoxOk 4
      ⟨14011, 14139, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_410 :
    pcp029_evBoxOk 4
      ⟨14139, 14267, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_411 :
    pcp029_evBoxOk 4
      ⟨14267, 14395, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_412 :
    pcp029_evBoxOk 4
      ⟨14395, 14523, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_413 :
    pcp029_evBoxOk 4
      ⟨14523, 14651, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_414 :
    pcp029_evBoxOk 4
      ⟨14651, 14779, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_415 :
    pcp029_evBoxOk 4
      ⟨14779, 14907, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_416 :
    pcp029_evBoxOk 4
      ⟨14907, 15035, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_417 :
    pcp029_evBoxOk 4
      ⟨15035, 15163, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_418 :
    pcp029_evBoxOk 4
      ⟨15163, 15291, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_419 :
    pcp029_evBoxOk 4
      ⟨15291, 15419, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_420 :
    pcp029_evBoxOk 4
      ⟨15419, 15547, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_421 :
    pcp029_evBoxOk 4
      ⟨15547, 15675, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_422 :
    pcp029_evBoxOk 4
      ⟨15675, 15803, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_423 :
    pcp029_evBoxOk 4
      ⟨15803, 15931, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_424 :
    pcp029_evBoxOk 4
      ⟨15931, 16187, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_425 :
    pcp029_evBoxOk 4
      ⟨16187, 16443, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_426 :
    pcp029_evBoxOk 4
      ⟨16443, 16699, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_427 :
    pcp029_evBoxOk 4
      ⟨16699, 16955, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_428 :
    pcp029_evBoxOk 4
      ⟨16955, 17211, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_429 :
    pcp029_evBoxOk 4
      ⟨17211, 17467, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_430 :
    pcp029_evBoxOk 4
      ⟨17467, 17723, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_431 :
    pcp029_evBoxOk 4
      ⟨17723, 17979, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_432 :
    pcp029_evBoxOk 4
      ⟨17979, 18235, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_433 :
    pcp029_evBoxOk 4
      ⟨18235, 18491, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_434 :
    pcp029_evBoxOk 4
      ⟨18491, 18747, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_435 :
    pcp029_evBoxOk 4
      ⟨18747, 19003, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_436 :
    pcp029_evBoxOk 4
      ⟨19003, 19259, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_437 :
    pcp029_evBoxOk 4
      ⟨19259, 19515, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_438 :
    pcp029_evBoxOk 4
      ⟨19515, 19771, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_439 :
    pcp029_evBoxOk 4
      ⟨19771, 20027, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_440 :
    pcp029_evBoxOk 4
      ⟨20027, 20283, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_441 :
    pcp029_evBoxOk 4
      ⟨20283, 20539, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_442 :
    pcp029_evBoxOk 4
      ⟨20539, 20795, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_443 :
    pcp029_evBoxOk 4
      ⟨20795, 21051, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_444 :
    pcp029_evBoxOk 4
      ⟨21051, 21307, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_445 :
    pcp029_evBoxOk 4
      ⟨21307, 21563, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_446 :
    pcp029_evBoxOk 4
      ⟨21563, 22075, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_447 :
    pcp029_evBoxOk 4
      ⟨22075, 22587, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_448 :
    pcp029_evBoxOk 4
      ⟨22587, 23099, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_449 :
    pcp029_evBoxOk 4
      ⟨23099, 23611, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_450 :
    pcp029_evBoxOk 4
      ⟨23611, 24123, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_451 :
    pcp029_evBoxOk 4
      ⟨24123, 24635, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_452 :
    pcp029_evBoxOk 4
      ⟨24635, 25147, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_453 :
    pcp029_evBoxOk 4
      ⟨25147, 25659, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_454 :
    pcp029_evBoxOk 4
      ⟨25659, 26171, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_455 :
    pcp029_evBoxOk 4
      ⟨26171, 26683, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_456 :
    pcp029_evBoxOk 4
      ⟨26683, 27195, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_457 :
    pcp029_evBoxOk 4
      ⟨27195, 27707, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_458 :
    pcp029_evBoxOk 4
      ⟨27707, 28219, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_459 :
    pcp029_evBoxOk 4
      ⟨28219, 28731, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_460 :
    pcp029_evBoxOk 4
      ⟨28731, 29243, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_461 :
    pcp029_evBoxOk 4
      ⟨29243, 29755, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_462 :
    pcp029_evBoxOk 4
      ⟨29755, 30267, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_463 :
    pcp029_evBoxOk 4
      ⟨30267, 30779, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_464 :
    pcp029_evBoxOk 4
      ⟨30779, 31291, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_465 :
    pcp029_evBoxOk 4
      ⟨31291, 31803, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_466 :
    pcp029_evBoxOk 4
      ⟨31803, 32315, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_467 :
    pcp029_evBoxOk 4
      ⟨32315, 32827, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_468 :
    pcp029_evBoxOk 4
      ⟨32827, 33851, 1024, 8, 5, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_469 :
    pcp029_evBoxOk 4
      ⟨33851, 34875, 1024, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_470 :
    pcp029_evBoxOk 4
      ⟨34875, 35899, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_471 :
    pcp029_evBoxOk 4
      ⟨35899, 36923, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_472 :
    pcp029_evBoxOk 4
      ⟨36923, 37947, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_473 :
    pcp029_evBoxOk 4
      ⟨37947, 38971, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_474 :
    pcp029_evBoxOk 4
      ⟨38971, 39995, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_475 :
    pcp029_evBoxOk 4
      ⟨39995, 41019, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_476 :
    pcp029_evBoxOk 4
      ⟨41019, 42043, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_477 :
    pcp029_evBoxOk 4
      ⟨42043, 43067, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_478 :
    pcp029_evBoxOk 4
      ⟨43067, 44091, 1024, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_479 :
    pcp029_evBoxOk 4
      ⟨44091, 45115, 1024, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_480 :
    pcp029_evBoxOk 4
      ⟨45115, 46139, 1024, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_481 :
    pcp029_evBoxOk 4
      ⟨46139, 47163, 1024, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_482 :
    pcp029_evBoxOk 4
      ⟨94326, 96315, 2048, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp029_ev4_s1_483 :
    pcp029_evBoxOk 4
      ⟨96315, 98304, 2048, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp029_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5565, 5567, 1024, 26, 8, 1⟩, ⟨5567, 5571, 1024, 26, 7, 2⟩, ⟨5571, 5575, 1024, 26, 8, 1⟩,
   ⟨5575, 5579, 1024, 26, 7, 1⟩, ⟨5579, 5587, 1024, 22, 8, 2⟩, ⟨5587, 5595, 1024, 22, 7, 2⟩,
   ⟨5595, 5603, 1024, 22, 7, 1⟩, ⟨5603, 5611, 1024, 22, 7, 1⟩, ⟨5611, 5619, 1024, 22, 7, 1⟩,
   ⟨5619, 5627, 1024, 22, 7, 1⟩, ⟨5627, 5635, 1024, 22, 7, 1⟩, ⟨5635, 5643, 1024, 22, 6, 1⟩,
   ⟨5643, 5659, 1024, 22, 7, 2⟩, ⟨5659, 5675, 1024, 22, 7, 1⟩, ⟨5675, 5691, 1024, 22, 7, 1⟩,
   ⟨5691, 5707, 1024, 22, 6, 1⟩, ⟨5707, 5723, 1024, 22, 6, 1⟩, ⟨5723, 5739, 1024, 22, 6, 1⟩,
   ⟨5739, 5755, 1024, 22, 6, 1⟩, ⟨5755, 5771, 1024, 22, 6, 1⟩, ⟨5771, 5787, 1024, 22, 6, 1⟩,
   ⟨5787, 5803, 1024, 22, 6, 1⟩, ⟨5803, 5819, 1024, 22, 6, 1⟩, ⟨5819, 5835, 1024, 22, 6, 1⟩,
   ⟨5835, 5851, 1024, 22, 6, 1⟩, ⟨5851, 5867, 1024, 22, 6, 1⟩, ⟨5867, 5899, 1024, 22, 7, 2⟩,
   ⟨5899, 5931, 1024, 22, 6, 1⟩, ⟨5931, 5963, 1024, 22, 6, 1⟩, ⟨5963, 5995, 1024, 22, 6, 1⟩,
   ⟨5995, 6027, 1024, 22, 6, 1⟩, ⟨6027, 6059, 1024, 22, 6, 1⟩, ⟨6059, 6091, 1024, 22, 6, 1⟩,
   ⟨6091, 6123, 1024, 22, 6, 1⟩, ⟨6123, 6155, 1024, 22, 6, 1⟩, ⟨6155, 6187, 1024, 21, 6, 1⟩,
   ⟨6187, 6219, 1024, 21, 5, 1⟩, ⟨6219, 6251, 1024, 21, 5, 1⟩, ⟨6251, 6283, 1024, 21, 5, 1⟩,
   ⟨6283, 6315, 1024, 21, 5, 1⟩, ⟨6315, 6347, 1024, 21, 5, 1⟩, ⟨6347, 6379, 1024, 21, 5, 1⟩,
   ⟨6379, 6411, 1024, 21, 5, 1⟩, ⟨6411, 6443, 1024, 21, 6, 1⟩, ⟨6443, 6475, 1024, 21, 6, 1⟩,
   ⟨6475, 6507, 1024, 21, 6, 1⟩, ⟨6507, 6539, 1024, 21, 6, 1⟩, ⟨6539, 6571, 1024, 21, 6, 1⟩,
   ⟨6571, 6603, 1024, 21, 6, 1⟩, ⟨6603, 6635, 1024, 21, 6, 1⟩, ⟨6635, 6667, 1024, 21, 6, 1⟩,
   ⟨6667, 6699, 1024, 21, 6, 1⟩, ⟨6699, 6731, 1024, 21, 6, 1⟩, ⟨6731, 6763, 1024, 21, 7, 1⟩,
   ⟨6763, 6779, 1024, 21, 6, 1⟩, ⟨6779, 6795, 1024, 21, 6, 1⟩, ⟨6795, 6811, 1024, 21, 6, 1⟩,
   ⟨6811, 6827, 1024, 21, 6, 1⟩, ⟨6827, 6843, 1024, 21, 6, 1⟩, ⟨6843, 6859, 1024, 21, 6, 1⟩]
def pcp029_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨6859, 6875, 1024, 21, 6, 1⟩, ⟨6875, 6891, 1024, 21, 6, 1⟩, ⟨6891, 6907, 1024, 21, 6, 1⟩,
   ⟨6907, 6923, 1024, 21, 6, 1⟩, ⟨6923, 6939, 1024, 21, 6, 1⟩, ⟨6939, 6955, 1024, 21, 6, 1⟩,
   ⟨6955, 6971, 1024, 21, 6, 1⟩, ⟨6971, 6987, 1024, 21, 6, 1⟩, ⟨6987, 7003, 1024, 21, 6, 1⟩,
   ⟨7003, 7019, 1024, 21, 6, 1⟩, ⟨7019, 7035, 1024, 21, 6, 1⟩, ⟨7035, 7051, 1024, 21, 6, 1⟩,
   ⟨7051, 7067, 1024, 21, 6, 1⟩, ⟨7067, 7083, 1024, 21, 6, 1⟩, ⟨7083, 7099, 1024, 21, 6, 1⟩,
   ⟨7099, 7115, 1024, 21, 6, 1⟩, ⟨7115, 7131, 1024, 21, 6, 1⟩, ⟨7131, 7147, 1024, 21, 6, 1⟩,
   ⟨7147, 7163, 1024, 21, 6, 1⟩, ⟨7163, 7179, 1024, 21, 6, 1⟩, ⟨7179, 7195, 1024, 21, 6, 1⟩,
   ⟨7195, 7211, 1024, 21, 6, 1⟩, ⟨7211, 7227, 1024, 21, 6, 1⟩, ⟨7227, 7243, 1024, 21, 6, 1⟩,
   ⟨7243, 7259, 1024, 21, 7, 1⟩, ⟨7259, 7275, 1024, 21, 7, 1⟩, ⟨7275, 7291, 1024, 21, 7, 1⟩,
   ⟨7291, 7307, 1024, 21, 7, 1⟩, ⟨7307, 7323, 1024, 21, 7, 1⟩, ⟨7323, 7339, 1024, 21, 7, 1⟩,
   ⟨7339, 7355, 1024, 21, 7, 1⟩, ⟨7355, 7371, 1024, 21, 7, 1⟩, ⟨7371, 7387, 1024, 21, 7, 1⟩,
   ⟨7387, 7403, 1024, 21, 7, 2⟩, ⟨7403, 7419, 1024, 21, 7, 2⟩, ⟨7419, 7435, 1024, 21, 7, 2⟩,
   ⟨7435, 7451, 1024, 21, 7, 2⟩, ⟨7451, 7467, 1024, 21, 7, 2⟩, ⟨7467, 7483, 1024, 21, 7, 2⟩,
   ⟨7483, 7499, 1024, 21, 7, 2⟩, ⟨7499, 7515, 1024, 21, 8, 2⟩, ⟨7515, 7523, 1024, 21, 6, 1⟩,
   ⟨7523, 7531, 1024, 21, 6, 1⟩, ⟨7531, 7539, 1024, 21, 6, 1⟩, ⟨7539, 7547, 1024, 21, 6, 1⟩,
   ⟨7547, 7555, 1024, 21, 6, 1⟩, ⟨7555, 7563, 1024, 21, 6, 1⟩, ⟨7563, 7571, 1024, 21, 6, 1⟩,
   ⟨7571, 7579, 1024, 21, 6, 1⟩, ⟨7579, 7587, 1024, 21, 6, 1⟩, ⟨7587, 7595, 1024, 21, 7, 1⟩,
   ⟨7595, 7603, 1024, 21, 7, 1⟩, ⟨7603, 7611, 1024, 21, 7, 1⟩, ⟨7611, 7619, 1024, 21, 7, 1⟩,
   ⟨7619, 7627, 1024, 21, 7, 1⟩, ⟨7627, 7635, 1024, 21, 7, 1⟩, ⟨7635, 7643, 1024, 21, 7, 1⟩,
   ⟨7643, 7651, 1024, 21, 7, 1⟩, ⟨7651, 7659, 1024, 21, 7, 1⟩, ⟨7659, 7667, 1024, 21, 7, 1⟩]
def pcp029_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨7667, 7675, 1024, 21, 7, 1⟩, ⟨7675, 7683, 1024, 21, 7, 1⟩, ⟨7683, 7691, 1024, 21, 7, 1⟩,
   ⟨7691, 7699, 1024, 21, 7, 1⟩, ⟨7699, 7707, 1024, 21, 7, 1⟩, ⟨7707, 7715, 1024, 21, 7, 1⟩,
   ⟨7715, 7723, 1024, 21, 7, 1⟩, ⟨7723, 7731, 1024, 21, 7, 1⟩, ⟨7731, 7739, 1024, 21, 7, 1⟩,
   ⟨7739, 7747, 1024, 21, 7, 1⟩, ⟨7747, 7755, 1024, 21, 7, 1⟩, ⟨7755, 7763, 1024, 21, 7, 1⟩,
   ⟨7763, 7771, 1024, 21, 7, 1⟩, ⟨7771, 7779, 1024, 21, 7, 1⟩, ⟨7779, 7787, 1024, 21, 7, 1⟩,
   ⟨7787, 7795, 1024, 21, 7, 1⟩, ⟨7795, 7803, 1024, 21, 7, 1⟩, ⟨7803, 7811, 1024, 21, 7, 1⟩,
   ⟨7811, 7819, 1024, 21, 7, 1⟩, ⟨7819, 7827, 1024, 21, 7, 1⟩, ⟨7827, 7835, 1024, 21, 6, 1⟩,
   ⟨7835, 7843, 1024, 21, 6, 1⟩, ⟨7843, 7851, 1024, 21, 6, 1⟩, ⟨7851, 7859, 1024, 21, 6, 1⟩,
   ⟨7859, 7867, 1024, 21, 6, 1⟩, ⟨7867, 7875, 1024, 21, 6, 1⟩, ⟨7875, 7883, 1024, 21, 6, 1⟩,
   ⟨7883, 7891, 1024, 21, 6, 1⟩, ⟨7891, 7899, 1024, 21, 6, 1⟩, ⟨7899, 7907, 1024, 21, 6, 1⟩,
   ⟨7907, 7915, 1024, 21, 6, 1⟩, ⟨7915, 7923, 1024, 21, 6, 1⟩, ⟨7923, 7931, 1024, 21, 6, 1⟩,
   ⟨7931, 7939, 1024, 21, 6, 1⟩, ⟨7939, 7947, 1024, 21, 6, 1⟩, ⟨7947, 7955, 1024, 21, 6, 1⟩,
   ⟨7955, 7963, 1024, 21, 6, 1⟩, ⟨7963, 7971, 1024, 21, 6, 1⟩, ⟨7971, 7987, 1024, 21, 8, 2⟩,
   ⟨7987, 8003, 1024, 21, 7, 2⟩, ⟨8003, 8019, 1024, 21, 7, 2⟩, ⟨8019, 8035, 1024, 21, 7, 2⟩,
   ⟨8035, 8051, 1024, 21, 7, 2⟩, ⟨8051, 8067, 1024, 21, 7, 2⟩, ⟨8067, 8083, 1024, 21, 7, 1⟩,
   ⟨8083, 8099, 1024, 21, 7, 1⟩, ⟨8099, 8115, 1024, 21, 7, 1⟩, ⟨8115, 8131, 1024, 21, 7, 1⟩,
   ⟨8131, 8147, 1024, 21, 7, 1⟩, ⟨8147, 8163, 1024, 21, 6, 1⟩, ⟨8163, 8179, 1024, 21, 6, 1⟩,
   ⟨8179, 8195, 1024, 21, 6, 1⟩, ⟨8195, 8211, 1024, 20, 6, 1⟩, ⟨8211, 8227, 1024, 20, 6, 1⟩,
   ⟨8227, 8243, 1024, 20, 6, 1⟩, ⟨8243, 8259, 1024, 20, 6, 1⟩, ⟨8259, 8275, 1024, 20, 6, 1⟩,
   ⟨8275, 8291, 1024, 20, 6, 1⟩, ⟨8291, 8307, 1024, 20, 6, 1⟩, ⟨8307, 8323, 1024, 20, 6, 1⟩]
def pcp029_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨8323, 8339, 1024, 20, 6, 1⟩, ⟨8339, 8355, 1024, 20, 6, 1⟩, ⟨8355, 8371, 1024, 20, 6, 1⟩,
   ⟨8371, 8387, 1024, 20, 6, 1⟩, ⟨8387, 8403, 1024, 20, 6, 1⟩, ⟨8403, 8419, 1024, 20, 6, 1⟩,
   ⟨8419, 8435, 1024, 20, 6, 1⟩, ⟨8435, 8451, 1024, 20, 6, 1⟩, ⟨8451, 8467, 1024, 20, 6, 1⟩,
   ⟨8467, 8483, 1024, 20, 6, 1⟩, ⟨8483, 8499, 1024, 20, 6, 1⟩, ⟨8499, 8515, 1024, 20, 6, 1⟩,
   ⟨8515, 8531, 1024, 20, 6, 1⟩, ⟨8531, 8547, 1024, 20, 6, 1⟩, ⟨8547, 8563, 1024, 20, 6, 1⟩,
   ⟨8563, 8579, 1024, 20, 6, 1⟩, ⟨8579, 8595, 1024, 20, 6, 1⟩, ⟨8595, 8611, 1024, 20, 6, 1⟩,
   ⟨8611, 8627, 1024, 20, 6, 1⟩, ⟨8627, 8643, 1024, 20, 6, 1⟩, ⟨8643, 8659, 1024, 20, 6, 1⟩,
   ⟨8659, 8675, 1024, 20, 6, 1⟩, ⟨8675, 8691, 1024, 20, 6, 1⟩, ⟨8691, 8707, 1024, 20, 6, 1⟩,
   ⟨8707, 8723, 1024, 20, 6, 1⟩, ⟨8723, 8739, 1024, 20, 6, 1⟩, ⟨8739, 8755, 1024, 20, 6, 1⟩,
   ⟨8755, 8771, 1024, 20, 6, 1⟩, ⟨8771, 8787, 1024, 20, 6, 1⟩, ⟨8787, 8803, 1024, 20, 6, 1⟩,
   ⟨8803, 8819, 1024, 20, 6, 1⟩, ⟨8819, 8835, 1024, 20, 6, 1⟩, ⟨8835, 8851, 1024, 20, 6, 1⟩,
   ⟨8851, 8867, 1024, 20, 6, 1⟩, ⟨8867, 8883, 1024, 20, 6, 1⟩, ⟨8883, 8899, 1024, 20, 6, 1⟩,
   ⟨8899, 8915, 1024, 20, 6, 1⟩, ⟨8915, 8931, 1024, 20, 6, 1⟩, ⟨8931, 8947, 1024, 20, 5, 1⟩,
   ⟨8947, 8963, 1024, 20, 5, 1⟩, ⟨8963, 8979, 1024, 20, 5, 1⟩, ⟨8979, 8995, 1024, 20, 5, 1⟩,
   ⟨8995, 9011, 1024, 20, 5, 1⟩, ⟨9011, 9027, 1024, 20, 5, 1⟩, ⟨9027, 9043, 1024, 20, 5, 1⟩,
   ⟨9043, 9059, 1024, 20, 5, 1⟩, ⟨9059, 9075, 1024, 20, 5, 1⟩, ⟨9075, 9091, 1024, 20, 5, 1⟩,
   ⟨9091, 9107, 1024, 20, 5, 1⟩, ⟨9107, 9123, 1024, 20, 5, 1⟩, ⟨9123, 9139, 1024, 20, 5, 1⟩,
   ⟨9139, 9155, 1024, 20, 5, 1⟩, ⟨9155, 9171, 1024, 20, 5, 1⟩, ⟨9171, 9187, 1024, 20, 5, 1⟩,
   ⟨9187, 9203, 1024, 20, 5, 1⟩, ⟨9203, 9219, 1024, 20, 5, 1⟩, ⟨9219, 9235, 1024, 20, 5, 1⟩,
   ⟨9235, 9251, 1024, 20, 5, 1⟩, ⟨9251, 9267, 1024, 20, 5, 1⟩, ⟨9267, 9283, 1024, 20, 5, 1⟩]
def pcp029_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨9283, 9299, 1024, 20, 5, 1⟩, ⟨9299, 9315, 1024, 20, 5, 1⟩, ⟨9315, 9331, 1024, 20, 5, 1⟩,
   ⟨9331, 9347, 1024, 20, 5, 1⟩, ⟨9347, 9363, 1024, 20, 5, 1⟩, ⟨9363, 9379, 1024, 20, 5, 1⟩,
   ⟨9379, 9395, 1024, 20, 5, 1⟩, ⟨9395, 9411, 1024, 20, 5, 1⟩, ⟨9411, 9427, 1024, 20, 5, 1⟩,
   ⟨9427, 9443, 1024, 20, 5, 1⟩, ⟨9443, 9459, 1024, 20, 5, 1⟩, ⟨9459, 9475, 1024, 20, 5, 1⟩,
   ⟨9475, 9491, 1024, 20, 5, 1⟩, ⟨9491, 9507, 1024, 20, 5, 1⟩, ⟨9507, 9523, 1024, 20, 5, 1⟩,
   ⟨9523, 9539, 1024, 20, 5, 1⟩, ⟨9539, 9555, 1024, 20, 5, 1⟩, ⟨9555, 9571, 1024, 20, 5, 1⟩,
   ⟨9571, 9587, 1024, 20, 5, 1⟩, ⟨9587, 9603, 1024, 20, 6, 1⟩, ⟨9603, 9619, 1024, 20, 6, 1⟩,
   ⟨9619, 9635, 1024, 20, 6, 1⟩, ⟨9635, 9651, 1024, 20, 6, 1⟩, ⟨9651, 9667, 1024, 20, 6, 1⟩,
   ⟨9667, 9683, 1024, 20, 6, 1⟩, ⟨9683, 9699, 1024, 20, 6, 1⟩, ⟨9699, 9715, 1024, 20, 6, 1⟩,
   ⟨9715, 9731, 1024, 20, 6, 1⟩, ⟨9731, 9747, 1024, 20, 6, 1⟩, ⟨9747, 9763, 1024, 20, 6, 1⟩,
   ⟨9763, 9779, 1024, 20, 6, 1⟩, ⟨9779, 9795, 1024, 20, 6, 1⟩, ⟨9795, 9811, 1024, 20, 6, 1⟩,
   ⟨9811, 9827, 1024, 20, 6, 1⟩, ⟨9827, 9843, 1024, 20, 6, 1⟩, ⟨9843, 9859, 1024, 20, 6, 1⟩,
   ⟨9859, 9875, 1024, 20, 6, 1⟩, ⟨9875, 9891, 1024, 20, 6, 1⟩, ⟨9891, 9907, 1024, 20, 6, 1⟩,
   ⟨9907, 9923, 1024, 20, 6, 1⟩, ⟨9923, 9939, 1024, 20, 6, 1⟩, ⟨9939, 9955, 1024, 20, 6, 1⟩,
   ⟨9955, 9971, 1024, 20, 6, 1⟩, ⟨9971, 9987, 1024, 20, 6, 1⟩, ⟨9987, 10003, 1024, 20, 6, 1⟩,
   ⟨10003, 10019, 1024, 20, 6, 1⟩, ⟨10019, 10035, 1024, 20, 6, 1⟩, ⟨10035, 10051, 1024, 20, 6, 1⟩,
   ⟨10051, 10067, 1024, 20, 6, 1⟩, ⟨10067, 10083, 1024, 20, 6, 1⟩, ⟨10083, 10099, 1024, 20, 6, 1⟩,
   ⟨10099, 10115, 1024, 20, 6, 1⟩, ⟨10115, 10131, 1024, 20, 6, 1⟩, ⟨10131, 10147, 1024, 20, 6, 1⟩,
   ⟨10147, 10163, 1024, 20, 6, 1⟩, ⟨10163, 10179, 1024, 20, 7, 1⟩, ⟨10179, 10195, 1024, 20, 7, 1⟩,
   ⟨10195, 10211, 1024, 20, 7, 1⟩, ⟨10211, 10227, 1024, 20, 7, 2⟩, ⟨10227, 10243, 1024, 20, 7, 2⟩]
def pcp029_ev4_s1_boxes_c5 : List EvenFastBox :=
  [⟨10243, 10259, 1024, 19, 7, 2⟩, ⟨10259, 10275, 1024, 19, 7, 2⟩, ⟨10275, 10291, 1024, 19, 8, 2⟩,
   ⟨10291, 10299, 1024, 19, 6, 1⟩, ⟨10299, 10307, 1024, 19, 6, 1⟩, ⟨10307, 10315, 1024, 19, 6, 1⟩,
   ⟨10315, 10323, 1024, 19, 6, 1⟩, ⟨10323, 10331, 1024, 19, 6, 1⟩, ⟨10331, 10339, 1024, 19, 6, 1⟩,
   ⟨10339, 10347, 1024, 19, 6, 1⟩, ⟨10347, 10355, 1024, 19, 6, 1⟩, ⟨10355, 10363, 1024, 19, 6, 1⟩,
   ⟨10363, 10371, 1024, 19, 6, 1⟩, ⟨10371, 10379, 1024, 19, 6, 1⟩, ⟨10379, 10387, 1024, 19, 6, 1⟩,
   ⟨10387, 10395, 1024, 19, 6, 1⟩, ⟨10395, 10403, 1024, 19, 6, 1⟩, ⟨10403, 10411, 1024, 19, 6, 1⟩,
   ⟨10411, 10419, 1024, 19, 6, 1⟩, ⟨10419, 10427, 1024, 19, 6, 1⟩, ⟨10427, 10435, 1024, 19, 6, 1⟩,
   ⟨10435, 10443, 1024, 19, 6, 1⟩, ⟨10443, 10451, 1024, 19, 6, 1⟩, ⟨10451, 10459, 1024, 19, 6, 1⟩,
   ⟨10459, 10467, 1024, 19, 6, 1⟩, ⟨10467, 10475, 1024, 19, 6, 1⟩, ⟨10475, 10483, 1024, 19, 6, 1⟩,
   ⟨10483, 10491, 1024, 19, 6, 1⟩, ⟨10491, 10499, 1024, 19, 6, 1⟩, ⟨10499, 10507, 1024, 19, 6, 1⟩,
   ⟨10507, 10523, 1024, 19, 7, 2⟩, ⟨10523, 10539, 1024, 19, 7, 2⟩, ⟨10539, 10555, 1024, 19, 7, 2⟩,
   ⟨10555, 10571, 1024, 19, 6, 2⟩, ⟨10571, 10587, 1024, 19, 7, 1⟩, ⟨10587, 10603, 1024, 19, 7, 1⟩,
   ⟨10603, 10619, 1024, 19, 6, 1⟩, ⟨10619, 10635, 1024, 19, 6, 1⟩, ⟨10635, 10651, 1024, 19, 6, 1⟩,
   ⟨10651, 10667, 1024, 19, 6, 1⟩, ⟨10667, 10683, 1024, 19, 6, 1⟩, ⟨10683, 10699, 1024, 19, 6, 1⟩,
   ⟨10699, 10715, 1024, 19, 6, 1⟩, ⟨10715, 10731, 1024, 19, 6, 1⟩, ⟨10731, 10747, 1024, 19, 6, 1⟩,
   ⟨10747, 10763, 1024, 19, 6, 1⟩, ⟨10763, 10779, 1024, 19, 6, 1⟩, ⟨10779, 10795, 1024, 19, 6, 1⟩,
   ⟨10795, 10811, 1024, 19, 5, 1⟩, ⟨10811, 10827, 1024, 19, 5, 1⟩, ⟨10827, 10843, 1024, 19, 5, 1⟩,
   ⟨10843, 10859, 1024, 19, 5, 1⟩, ⟨10859, 10875, 1024, 19, 5, 1⟩, ⟨10875, 10891, 1024, 19, 5, 1⟩,
   ⟨10891, 10907, 1024, 19, 5, 1⟩, ⟨10907, 10923, 1024, 19, 5, 1⟩, ⟨10923, 10939, 1024, 19, 5, 1⟩,
   ⟨10939, 10971, 1024, 19, 6, 2⟩, ⟨10971, 11003, 1024, 19, 6, 1⟩, ⟨11003, 11035, 1024, 19, 6, 1⟩]
def pcp029_ev4_s1_boxes_c6 : List EvenFastBox :=
  [⟨11035, 11067, 1024, 19, 6, 1⟩, ⟨11067, 11099, 1024, 19, 5, 1⟩, ⟨11099, 11131, 1024, 19, 5, 1⟩,
   ⟨11131, 11163, 1024, 19, 5, 1⟩, ⟨11163, 11195, 1024, 19, 5, 1⟩, ⟨11195, 11227, 1024, 19, 5, 1⟩,
   ⟨11227, 11259, 1024, 19, 5, 1⟩, ⟨11259, 11291, 1024, 19, 5, 1⟩, ⟨11291, 11323, 1024, 19, 5, 1⟩,
   ⟨11323, 11355, 1024, 19, 5, 1⟩, ⟨11355, 11387, 1024, 19, 5, 1⟩, ⟨11387, 11419, 1024, 19, 5, 1⟩,
   ⟨11419, 11451, 1024, 19, 5, 1⟩, ⟨11451, 11483, 1024, 19, 5, 1⟩, ⟨11483, 11515, 1024, 19, 5, 1⟩,
   ⟨11515, 11547, 1024, 19, 5, 1⟩, ⟨11547, 11579, 1024, 19, 5, 1⟩, ⟨11579, 11611, 1024, 19, 5, 1⟩,
   ⟨11611, 11643, 1024, 19, 5, 1⟩, ⟨11643, 11707, 1024, 19, 7, 2⟩, ⟨11707, 11771, 1024, 19, 5, 1⟩,
   ⟨11771, 11835, 1024, 19, 5, 1⟩, ⟨11835, 11899, 1024, 19, 5, 1⟩, ⟨11899, 11963, 1024, 19, 5, 1⟩,
   ⟨11963, 12027, 1024, 19, 5, 1⟩, ⟨12027, 12091, 1024, 19, 5, 1⟩, ⟨12091, 12155, 1024, 19, 4, 1⟩,
   ⟨12155, 12219, 1024, 19, 4, 1⟩, ⟨12219, 12283, 1024, 19, 4, 1⟩, ⟨12283, 12347, 1024, 19, 4, 1⟩,
   ⟨12347, 12411, 1024, 18, 4, 1⟩, ⟨12411, 12475, 1024, 18, 4, 1⟩, ⟨12475, 12539, 1024, 18, 4, 1⟩,
   ⟨12539, 12603, 1024, 18, 4, 1⟩, ⟨12603, 12667, 1024, 18, 4, 1⟩, ⟨12667, 12731, 1024, 18, 4, 1⟩,
   ⟨12731, 12795, 1024, 18, 4, 1⟩, ⟨12795, 12859, 1024, 18, 4, 1⟩, ⟨12859, 12923, 1024, 18, 4, 1⟩,
   ⟨12923, 12987, 1024, 18, 4, 1⟩, ⟨12987, 13051, 1024, 18, 4, 1⟩, ⟨13051, 13115, 1024, 18, 4, 1⟩,
   ⟨13115, 13243, 1024, 18, 5, 1⟩, ⟨13243, 13371, 1024, 18, 5, 1⟩, ⟨13371, 13499, 1024, 18, 4, 1⟩,
   ⟨13499, 13627, 1024, 18, 4, 1⟩, ⟨13627, 13755, 1024, 18, 4, 1⟩, ⟨13755, 13883, 1024, 18, 4, 1⟩,
   ⟨13883, 14011, 1024, 18, 4, 1⟩, ⟨14011, 14139, 1024, 18, 4, 1⟩, ⟨14139, 14267, 1024, 18, 4, 1⟩,
   ⟨14267, 14395, 1024, 18, 4, 1⟩, ⟨14395, 14523, 1024, 17, 4, 1⟩, ⟨14523, 14651, 1024, 17, 4, 1⟩,
   ⟨14651, 14779, 1024, 17, 4, 1⟩, ⟨14779, 14907, 1024, 17, 4, 1⟩, ⟨14907, 15035, 1024, 17, 4, 1⟩,
   ⟨15035, 15163, 1024, 17, 3, 1⟩, ⟨15163, 15291, 1024, 17, 3, 1⟩, ⟨15291, 15419, 1024, 17, 3, 1⟩]
def pcp029_ev4_s1_boxes_c7 : List EvenFastBox :=
  [⟨15419, 15547, 1024, 17, 3, 1⟩, ⟨15547, 15675, 1024, 17, 3, 1⟩, ⟨15675, 15803, 1024, 17, 3, 1⟩,
   ⟨15803, 15931, 1024, 17, 3, 1⟩, ⟨15931, 16187, 1024, 17, 5, 1⟩, ⟨16187, 16443, 1024, 17, 4, 1⟩,
   ⟨16443, 16699, 1024, 16, 4, 1⟩, ⟨16699, 16955, 1024, 16, 4, 1⟩, ⟨16955, 17211, 1024, 16, 4, 1⟩,
   ⟨17211, 17467, 1024, 16, 4, 1⟩, ⟨17467, 17723, 1024, 16, 3, 1⟩, ⟨17723, 17979, 1024, 16, 3, 1⟩,
   ⟨17979, 18235, 1024, 16, 3, 1⟩, ⟨18235, 18491, 1024, 16, 3, 1⟩, ⟨18491, 18747, 1024, 15, 3, 1⟩,
   ⟨18747, 19003, 1024, 15, 3, 1⟩, ⟨19003, 19259, 1024, 15, 3, 1⟩, ⟨19259, 19515, 1024, 15, 3, 1⟩,
   ⟨19515, 19771, 1024, 15, 3, 1⟩, ⟨19771, 20027, 1024, 15, 3, 1⟩, ⟨20027, 20283, 1024, 15, 3, 1⟩,
   ⟨20283, 20539, 1024, 15, 3, 1⟩, ⟨20539, 20795, 1024, 14, 3, 1⟩, ⟨20795, 21051, 1024, 14, 3, 1⟩,
   ⟨21051, 21307, 1024, 14, 3, 1⟩, ⟨21307, 21563, 1024, 14, 3, 1⟩, ⟨21563, 22075, 1024, 14, 4, 1⟩,
   ⟨22075, 22587, 1024, 14, 4, 1⟩, ⟨22587, 23099, 1024, 13, 3, 1⟩, ⟨23099, 23611, 1024, 13, 3, 1⟩,
   ⟨23611, 24123, 1024, 13, 3, 1⟩, ⟨24123, 24635, 1024, 13, 3, 1⟩, ⟨24635, 25147, 1024, 12, 3, 1⟩,
   ⟨25147, 25659, 1024, 12, 3, 1⟩, ⟨25659, 26171, 1024, 12, 3, 1⟩, ⟨26171, 26683, 1024, 12, 3, 1⟩,
   ⟨26683, 27195, 1024, 11, 3, 1⟩, ⟨27195, 27707, 1024, 11, 3, 1⟩, ⟨27707, 28219, 1024, 11, 3, 1⟩,
   ⟨28219, 28731, 1024, 11, 3, 1⟩, ⟨28731, 29243, 1024, 10, 3, 1⟩, ⟨29243, 29755, 1024, 10, 3, 1⟩,
   ⟨29755, 30267, 1024, 10, 3, 1⟩, ⟨30267, 30779, 1024, 10, 3, 1⟩, ⟨30779, 31291, 1024, 9, 3, 1⟩,
   ⟨31291, 31803, 1024, 9, 3, 1⟩, ⟨31803, 32315, 1024, 9, 3, 1⟩, ⟨32315, 32827, 1024, 9, 3, 1⟩,
   ⟨32827, 33851, 1024, 8, 5, 1⟩, ⟨33851, 34875, 1024, 8, 4, 1⟩, ⟨34875, 35899, 1024, 7, 3, 1⟩,
   ⟨35899, 36923, 1024, 7, 3, 1⟩, ⟨36923, 37947, 1024, 6, 3, 1⟩, ⟨37947, 38971, 1024, 6, 3, 1⟩,
   ⟨38971, 39995, 1024, 5, 3, 1⟩, ⟨39995, 41019, 1024, 5, 3, 1⟩, ⟨41019, 42043, 1024, 4, 3, 1⟩,
   ⟨42043, 43067, 1024, 4, 3, 1⟩, ⟨43067, 44091, 1024, 3, 3, 1⟩, ⟨44091, 45115, 1024, 3, 3, 1⟩]
def pcp029_ev4_s1_boxes_c8 : List EvenFastBox :=
  [⟨45115, 46139, 1024, 2, 2, 1⟩, ⟨46139, 47163, 1024, 2, 2, 1⟩, ⟨94326, 96315, 2048, 1, 1, 1⟩,
   ⟨96315, 98304, 2048, 1, 1, 1⟩]
def pcp029_ev4_s1_boxes : List EvenFastBox :=
  pcp029_ev4_s1_boxes_c0 ++ pcp029_ev4_s1_boxes_c1 ++ pcp029_ev4_s1_boxes_c2 ++
  pcp029_ev4_s1_boxes_c3 ++ pcp029_ev4_s1_boxes_c4 ++ pcp029_ev4_s1_boxes_c5 ++
  pcp029_ev4_s1_boxes_c6 ++ pcp029_ev4_s1_boxes_c7 ++ pcp029_ev4_s1_boxes_c8
private theorem pcp029_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      6859 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      5565 1024 (pcp029_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_59 <|
  hr
private theorem pcp029_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      7667 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      6859 1024 (pcp029_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_119 <|
  hr
private theorem pcp029_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      8323 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      7667 1024 (pcp029_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_179 <|
  hr
private theorem pcp029_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      9283 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      8323 1024 (pcp029_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_239 <|
  hr
private theorem pcp029_ev4_s1_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      10243 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      9283 1024 (pcp029_ev4_s1_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_299 <|
  hr
private theorem pcp029_ev4_s1_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      11035 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      10243 1024 (pcp029_ev4_s1_boxes_c5 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_335 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_336 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_337 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_338 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_339 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_340 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_341 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_342 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_343 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_344 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_345 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_346 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_347 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_348 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_349 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_350 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_351 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_352 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_353 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_354 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_355 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_356 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_357 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_358 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_359 <|
  hr
private theorem pcp029_ev4_s1_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      15419 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      11035 1024 (pcp029_ev4_s1_boxes_c6 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_360 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_361 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_362 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_363 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_364 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_365 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_366 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_367 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_368 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_369 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_370 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_371 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_372 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_373 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_374 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_375 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_376 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_377 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_378 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_379 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_380 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_381 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_382 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_383 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_384 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_385 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_386 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_387 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_388 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_389 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_390 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_391 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_392 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_393 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_394 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_395 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_396 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_397 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_398 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_399 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_400 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_401 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_402 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_403 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_404 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_405 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_406 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_407 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_408 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_409 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_410 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_411 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_412 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_413 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_414 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_415 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_416 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_417 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_418 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_419 <|
  hr
private theorem pcp029_ev4_s1_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      45115 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      15419 1024 (pcp029_ev4_s1_boxes_c7 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_420 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_421 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_422 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_423 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_424 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_425 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_426 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_427 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_428 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_429 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_430 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_431 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_432 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_433 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_434 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_435 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_436 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_437 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_438 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_439 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_440 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_441 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_442 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_443 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_444 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_445 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_446 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_447 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_448 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_449 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_450 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_451 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_452 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_453 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_454 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_455 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_456 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_457 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_458 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_459 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_460 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_461 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_462 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_463 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_464 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_465 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_466 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_467 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_468 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_469 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_470 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_471 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_472 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_473 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_474 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_475 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_476 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_477 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_478 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_479 <|
  hr
private theorem pcp029_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      45115 1024 pcp029_ev4_s1_boxes_c8 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_480 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_481 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_482 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp029_ev4_s1_483 <|
  checkEvenSegFast_nil (by decide)
theorem pcp029_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp029_m11 pcp029_m12 pcp029_m22
      pcp029_m11Col pcp029_m12Col pcp029_m22Col
      pcp029_hsI pcp029_hσI pcp029_heI
      4 48 1 98304 2048
      5565 1024 pcp029_ev4_s1_boxes = true :=
  pcp029_ev4_s1_ok_s0 <|
  pcp029_ev4_s1_ok_s1 <|
  pcp029_ev4_s1_ok_s2 <|
  pcp029_ev4_s1_ok_s3 <|
  pcp029_ev4_s1_ok_s4 <|
  pcp029_ev4_s1_ok_s5 <|
  pcp029_ev4_s1_ok_s6 <|
  pcp029_ev4_s1_ok_s7 <|
  pcp029_ev4_s1_ok_last

theorem pcp029_ev4_s1 :
    OnRect 2060 2068 5465 5490 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 4
        5565 1024 98304 2048) :=
  pcp029_evenSeg 4 5565 1024 (by decide) 98304 2048 (by decide)
    pcp029_ev4_s1_boxes rfl pcp029_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
