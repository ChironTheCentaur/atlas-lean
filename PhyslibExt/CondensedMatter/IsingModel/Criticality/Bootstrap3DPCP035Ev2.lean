/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP035Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[533/400,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp035_ev4_s0_0 :
    pcp035_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_1 :
    pcp035_evBoxOk 4
      ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_2 :
    pcp035_evBoxOk 4
      ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_3 :
    pcp035_evBoxOk 4
      ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_4 :
    pcp035_evBoxOk 4
      ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_5 :
    pcp035_evBoxOk 4
      ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_6 :
    pcp035_evBoxOk 4
      ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_7 :
    pcp035_evBoxOk 4
      ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_8 :
    pcp035_evBoxOk 4
      ⟨655, 657, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_9 :
    pcp035_evBoxOk 4
      ⟨657, 659, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_10 :
    pcp035_evBoxOk 4
      ⟨659, 661, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_11 :
    pcp035_evBoxOk 4
      ⟨661, 662, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_12 :
    pcp035_evBoxOk 4
      ⟨662, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_13 :
    pcp035_evBoxOk 4
      ⟨663, 664, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_14 :
    pcp035_evBoxOk 4
      ⟨664, 665, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_15 :
    pcp035_evBoxOk 4
      ⟨665, 666, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_16 :
    pcp035_evBoxOk 4
      ⟨1332, 1333, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_17 :
    pcp035_evBoxOk 4
      ⟨1333, 1334, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_18 :
    pcp035_evBoxOk 4
      ⟨2668, 2669, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s0_19 :
    pcp035_evBoxOk 4
      ⟨5338, 5339, 1024, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp035_ev4_s0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 2⟩, ⟨641, 643, 128, 22, 6, 1⟩, ⟨643, 645, 128, 22, 6, 1⟩,
   ⟨645, 647, 128, 22, 6, 1⟩, ⟨647, 649, 128, 22, 6, 1⟩, ⟨649, 651, 128, 22, 6, 1⟩,
   ⟨651, 653, 128, 22, 6, 1⟩, ⟨653, 655, 128, 22, 6, 1⟩, ⟨655, 657, 128, 22, 7, 1⟩,
   ⟨657, 659, 128, 22, 8, 1⟩, ⟨659, 661, 128, 22, 8, 2⟩, ⟨661, 662, 128, 22, 7, 1⟩,
   ⟨662, 663, 128, 22, 7, 1⟩, ⟨663, 664, 128, 22, 7, 2⟩, ⟨664, 665, 128, 22, 7, 2⟩,
   ⟨665, 666, 128, 22, 8, 2⟩, ⟨1332, 1333, 256, 26, 8, 2⟩, ⟨1333, 1334, 256, 26, 8, 2⟩,
   ⟨2668, 2669, 512, 26, 8, 2⟩, ⟨5338, 5339, 1024, 26, 9, 2⟩]
theorem pcp035_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 5339 1024 640 128 pcp035_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp035_ev4_s0 :
    OnRect 1030 1034 2665 2685 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 4
        640 128 5339 1024) :=
  pcp035_evenSeg 4 640 128 (by decide) 5339 1024 (by decide)
    pcp035_ev4_s0_boxes rfl pcp035_ev4_s0_ok

theorem pcp035_ev4_s1_0 :
    pcp035_evBoxOk 4
      ⟨5419, 5421, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_1 :
    pcp035_evBoxOk 4
      ⟨5421, 5425, 1024, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_2 :
    pcp035_evBoxOk 4
      ⟨5425, 5433, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_3 :
    pcp035_evBoxOk 4
      ⟨5433, 5441, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_4 :
    pcp035_evBoxOk 4
      ⟨5441, 5449, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_5 :
    pcp035_evBoxOk 4
      ⟨5449, 5457, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_6 :
    pcp035_evBoxOk 4
      ⟨5457, 5473, 1024, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_7 :
    pcp035_evBoxOk 4
      ⟨5473, 5489, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_8 :
    pcp035_evBoxOk 4
      ⟨5489, 5505, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_9 :
    pcp035_evBoxOk 4
      ⟨5505, 5521, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_10 :
    pcp035_evBoxOk 4
      ⟨5521, 5537, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_11 :
    pcp035_evBoxOk 4
      ⟨5537, 5553, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_12 :
    pcp035_evBoxOk 4
      ⟨5553, 5569, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_13 :
    pcp035_evBoxOk 4
      ⟨5569, 5585, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_14 :
    pcp035_evBoxOk 4
      ⟨5585, 5601, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_15 :
    pcp035_evBoxOk 4
      ⟨5601, 5617, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_16 :
    pcp035_evBoxOk 4
      ⟨5617, 5633, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_17 :
    pcp035_evBoxOk 4
      ⟨5633, 5665, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_18 :
    pcp035_evBoxOk 4
      ⟨5665, 5697, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_19 :
    pcp035_evBoxOk 4
      ⟨5697, 5729, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_20 :
    pcp035_evBoxOk 4
      ⟨5729, 5761, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_21 :
    pcp035_evBoxOk 4
      ⟨5761, 5793, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_22 :
    pcp035_evBoxOk 4
      ⟨5793, 5825, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_23 :
    pcp035_evBoxOk 4
      ⟨5825, 5857, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_24 :
    pcp035_evBoxOk 4
      ⟨5857, 5889, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_25 :
    pcp035_evBoxOk 4
      ⟨5889, 5921, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_26 :
    pcp035_evBoxOk 4
      ⟨5921, 5953, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_27 :
    pcp035_evBoxOk 4
      ⟨5953, 5985, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_28 :
    pcp035_evBoxOk 4
      ⟨5985, 6017, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_29 :
    pcp035_evBoxOk 4
      ⟨6017, 6049, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_30 :
    pcp035_evBoxOk 4
      ⟨6049, 6081, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_31 :
    pcp035_evBoxOk 4
      ⟨6081, 6113, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_32 :
    pcp035_evBoxOk 4
      ⟨6113, 6145, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_33 :
    pcp035_evBoxOk 4
      ⟨6145, 6177, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_34 :
    pcp035_evBoxOk 4
      ⟨6177, 6209, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_35 :
    pcp035_evBoxOk 4
      ⟨6209, 6241, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_36 :
    pcp035_evBoxOk 4
      ⟨6241, 6257, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_37 :
    pcp035_evBoxOk 4
      ⟨6257, 6273, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_38 :
    pcp035_evBoxOk 4
      ⟨6273, 6289, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_39 :
    pcp035_evBoxOk 4
      ⟨6289, 6305, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_40 :
    pcp035_evBoxOk 4
      ⟨6305, 6321, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_41 :
    pcp035_evBoxOk 4
      ⟨6321, 6337, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_42 :
    pcp035_evBoxOk 4
      ⟨6337, 6353, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_43 :
    pcp035_evBoxOk 4
      ⟨6353, 6369, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_44 :
    pcp035_evBoxOk 4
      ⟨6369, 6385, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_45 :
    pcp035_evBoxOk 4
      ⟨6385, 6401, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_46 :
    pcp035_evBoxOk 4
      ⟨6401, 6417, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_47 :
    pcp035_evBoxOk 4
      ⟨6417, 6433, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_48 :
    pcp035_evBoxOk 4
      ⟨6433, 6449, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_49 :
    pcp035_evBoxOk 4
      ⟨6449, 6465, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_50 :
    pcp035_evBoxOk 4
      ⟨6465, 6481, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_51 :
    pcp035_evBoxOk 4
      ⟨6481, 6497, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_52 :
    pcp035_evBoxOk 4
      ⟨6497, 6513, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_53 :
    pcp035_evBoxOk 4
      ⟨6513, 6529, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_54 :
    pcp035_evBoxOk 4
      ⟨6529, 6545, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_55 :
    pcp035_evBoxOk 4
      ⟨6545, 6561, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_56 :
    pcp035_evBoxOk 4
      ⟨6561, 6577, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_57 :
    pcp035_evBoxOk 4
      ⟨6577, 6593, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_58 :
    pcp035_evBoxOk 4
      ⟨6593, 6609, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_59 :
    pcp035_evBoxOk 4
      ⟨6609, 6625, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_60 :
    pcp035_evBoxOk 4
      ⟨6625, 6641, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_61 :
    pcp035_evBoxOk 4
      ⟨6641, 6657, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_62 :
    pcp035_evBoxOk 4
      ⟨6657, 6673, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_63 :
    pcp035_evBoxOk 4
      ⟨6673, 6689, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_64 :
    pcp035_evBoxOk 4
      ⟨6689, 6705, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_65 :
    pcp035_evBoxOk 4
      ⟨6705, 6721, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_66 :
    pcp035_evBoxOk 4
      ⟨6721, 6737, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_67 :
    pcp035_evBoxOk 4
      ⟨6737, 6753, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_68 :
    pcp035_evBoxOk 4
      ⟨6753, 6769, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_69 :
    pcp035_evBoxOk 4
      ⟨6769, 6785, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_70 :
    pcp035_evBoxOk 4
      ⟨6785, 6801, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_71 :
    pcp035_evBoxOk 4
      ⟨6801, 6817, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_72 :
    pcp035_evBoxOk 4
      ⟨6817, 6833, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_73 :
    pcp035_evBoxOk 4
      ⟨6833, 6849, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_74 :
    pcp035_evBoxOk 4
      ⟨6849, 6865, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_75 :
    pcp035_evBoxOk 4
      ⟨6865, 6881, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_76 :
    pcp035_evBoxOk 4
      ⟨6881, 6897, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_77 :
    pcp035_evBoxOk 4
      ⟨6897, 6913, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_78 :
    pcp035_evBoxOk 4
      ⟨6913, 6929, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_79 :
    pcp035_evBoxOk 4
      ⟨6929, 6945, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_80 :
    pcp035_evBoxOk 4
      ⟨6945, 6961, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_81 :
    pcp035_evBoxOk 4
      ⟨6961, 6977, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_82 :
    pcp035_evBoxOk 4
      ⟨6977, 6993, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_83 :
    pcp035_evBoxOk 4
      ⟨6993, 7009, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_84 :
    pcp035_evBoxOk 4
      ⟨7009, 7025, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_85 :
    pcp035_evBoxOk 4
      ⟨7025, 7041, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_86 :
    pcp035_evBoxOk 4
      ⟨7041, 7057, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_87 :
    pcp035_evBoxOk 4
      ⟨7057, 7073, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_88 :
    pcp035_evBoxOk 4
      ⟨7073, 7089, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_89 :
    pcp035_evBoxOk 4
      ⟨7089, 7105, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_90 :
    pcp035_evBoxOk 4
      ⟨7105, 7121, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_91 :
    pcp035_evBoxOk 4
      ⟨7121, 7137, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_92 :
    pcp035_evBoxOk 4
      ⟨7137, 7153, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_93 :
    pcp035_evBoxOk 4
      ⟨7153, 7169, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_94 :
    pcp035_evBoxOk 4
      ⟨7169, 7185, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_95 :
    pcp035_evBoxOk 4
      ⟨7185, 7201, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_96 :
    pcp035_evBoxOk 4
      ⟨7201, 7217, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_97 :
    pcp035_evBoxOk 4
      ⟨7217, 7233, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_98 :
    pcp035_evBoxOk 4
      ⟨7233, 7249, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_99 :
    pcp035_evBoxOk 4
      ⟨7249, 7265, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_100 :
    pcp035_evBoxOk 4
      ⟨7265, 7281, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_101 :
    pcp035_evBoxOk 4
      ⟨7281, 7297, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_102 :
    pcp035_evBoxOk 4
      ⟨7297, 7313, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_103 :
    pcp035_evBoxOk 4
      ⟨7313, 7329, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_104 :
    pcp035_evBoxOk 4
      ⟨7329, 7345, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_105 :
    pcp035_evBoxOk 4
      ⟨7345, 7361, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_106 :
    pcp035_evBoxOk 4
      ⟨7361, 7377, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_107 :
    pcp035_evBoxOk 4
      ⟨7377, 7393, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_108 :
    pcp035_evBoxOk 4
      ⟨7393, 7409, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_109 :
    pcp035_evBoxOk 4
      ⟨7409, 7425, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_110 :
    pcp035_evBoxOk 4
      ⟨7425, 7441, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_111 :
    pcp035_evBoxOk 4
      ⟨7441, 7457, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_112 :
    pcp035_evBoxOk 4
      ⟨7457, 7473, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_113 :
    pcp035_evBoxOk 4
      ⟨7473, 7489, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_114 :
    pcp035_evBoxOk 4
      ⟨7489, 7505, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_115 :
    pcp035_evBoxOk 4
      ⟨7505, 7521, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_116 :
    pcp035_evBoxOk 4
      ⟨7521, 7537, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_117 :
    pcp035_evBoxOk 4
      ⟨7537, 7553, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_118 :
    pcp035_evBoxOk 4
      ⟨7553, 7569, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_119 :
    pcp035_evBoxOk 4
      ⟨7569, 7585, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_120 :
    pcp035_evBoxOk 4
      ⟨7585, 7601, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_121 :
    pcp035_evBoxOk 4
      ⟨7601, 7617, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_122 :
    pcp035_evBoxOk 4
      ⟨7617, 7633, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_123 :
    pcp035_evBoxOk 4
      ⟨7633, 7649, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_124 :
    pcp035_evBoxOk 4
      ⟨7649, 7665, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_125 :
    pcp035_evBoxOk 4
      ⟨7665, 7681, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_126 :
    pcp035_evBoxOk 4
      ⟨7681, 7697, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_127 :
    pcp035_evBoxOk 4
      ⟨7697, 7713, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_128 :
    pcp035_evBoxOk 4
      ⟨7713, 7729, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_129 :
    pcp035_evBoxOk 4
      ⟨7729, 7745, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_130 :
    pcp035_evBoxOk 4
      ⟨7745, 7761, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_131 :
    pcp035_evBoxOk 4
      ⟨7761, 7777, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_132 :
    pcp035_evBoxOk 4
      ⟨7777, 7793, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_133 :
    pcp035_evBoxOk 4
      ⟨7793, 7809, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_134 :
    pcp035_evBoxOk 4
      ⟨7809, 7825, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_135 :
    pcp035_evBoxOk 4
      ⟨7825, 7841, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_136 :
    pcp035_evBoxOk 4
      ⟨7841, 7857, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_137 :
    pcp035_evBoxOk 4
      ⟨7857, 7873, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_138 :
    pcp035_evBoxOk 4
      ⟨7873, 7889, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_139 :
    pcp035_evBoxOk 4
      ⟨7889, 7905, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_140 :
    pcp035_evBoxOk 4
      ⟨7905, 7921, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_141 :
    pcp035_evBoxOk 4
      ⟨7921, 7937, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_142 :
    pcp035_evBoxOk 4
      ⟨7937, 7953, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_143 :
    pcp035_evBoxOk 4
      ⟨7953, 7969, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_144 :
    pcp035_evBoxOk 4
      ⟨7969, 7985, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_145 :
    pcp035_evBoxOk 4
      ⟨7985, 8001, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_146 :
    pcp035_evBoxOk 4
      ⟨8001, 8017, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_147 :
    pcp035_evBoxOk 4
      ⟨8017, 8033, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_148 :
    pcp035_evBoxOk 4
      ⟨8033, 8049, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_149 :
    pcp035_evBoxOk 4
      ⟨8049, 8065, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_150 :
    pcp035_evBoxOk 4
      ⟨8065, 8081, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_151 :
    pcp035_evBoxOk 4
      ⟨8081, 8097, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_152 :
    pcp035_evBoxOk 4
      ⟨8097, 8113, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_153 :
    pcp035_evBoxOk 4
      ⟨8113, 8129, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_154 :
    pcp035_evBoxOk 4
      ⟨8129, 8145, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_155 :
    pcp035_evBoxOk 4
      ⟨8145, 8161, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_156 :
    pcp035_evBoxOk 4
      ⟨8161, 8177, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_157 :
    pcp035_evBoxOk 4
      ⟨8177, 8193, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_158 :
    pcp035_evBoxOk 4
      ⟨8193, 8209, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_159 :
    pcp035_evBoxOk 4
      ⟨8209, 8225, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_160 :
    pcp035_evBoxOk 4
      ⟨8225, 8241, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_161 :
    pcp035_evBoxOk 4
      ⟨8241, 8257, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_162 :
    pcp035_evBoxOk 4
      ⟨8257, 8273, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_163 :
    pcp035_evBoxOk 4
      ⟨8273, 8289, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_164 :
    pcp035_evBoxOk 4
      ⟨8289, 8305, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_165 :
    pcp035_evBoxOk 4
      ⟨8305, 8321, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_166 :
    pcp035_evBoxOk 4
      ⟨8321, 8337, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_167 :
    pcp035_evBoxOk 4
      ⟨8337, 8353, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_168 :
    pcp035_evBoxOk 4
      ⟨8353, 8369, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_169 :
    pcp035_evBoxOk 4
      ⟨8369, 8385, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_170 :
    pcp035_evBoxOk 4
      ⟨8385, 8401, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_171 :
    pcp035_evBoxOk 4
      ⟨8401, 8417, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_172 :
    pcp035_evBoxOk 4
      ⟨8417, 8433, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_173 :
    pcp035_evBoxOk 4
      ⟨8433, 8449, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_174 :
    pcp035_evBoxOk 4
      ⟨8449, 8465, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_175 :
    pcp035_evBoxOk 4
      ⟨8465, 8481, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_176 :
    pcp035_evBoxOk 4
      ⟨8481, 8497, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_177 :
    pcp035_evBoxOk 4
      ⟨8497, 8513, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_178 :
    pcp035_evBoxOk 4
      ⟨8513, 8529, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_179 :
    pcp035_evBoxOk 4
      ⟨8529, 8545, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_180 :
    pcp035_evBoxOk 4
      ⟨8545, 8561, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_181 :
    pcp035_evBoxOk 4
      ⟨8561, 8577, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_182 :
    pcp035_evBoxOk 4
      ⟨8577, 8593, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_183 :
    pcp035_evBoxOk 4
      ⟨8593, 8609, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_184 :
    pcp035_evBoxOk 4
      ⟨8609, 8625, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_185 :
    pcp035_evBoxOk 4
      ⟨8625, 8641, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_186 :
    pcp035_evBoxOk 4
      ⟨8641, 8657, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_187 :
    pcp035_evBoxOk 4
      ⟨8657, 8673, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_188 :
    pcp035_evBoxOk 4
      ⟨8673, 8689, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_189 :
    pcp035_evBoxOk 4
      ⟨8689, 8705, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_190 :
    pcp035_evBoxOk 4
      ⟨8705, 8721, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_191 :
    pcp035_evBoxOk 4
      ⟨8721, 8737, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_192 :
    pcp035_evBoxOk 4
      ⟨8737, 8753, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_193 :
    pcp035_evBoxOk 4
      ⟨8753, 8769, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_194 :
    pcp035_evBoxOk 4
      ⟨8769, 8785, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_195 :
    pcp035_evBoxOk 4
      ⟨8785, 8801, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_196 :
    pcp035_evBoxOk 4
      ⟨8801, 8817, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_197 :
    pcp035_evBoxOk 4
      ⟨8817, 8833, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_198 :
    pcp035_evBoxOk 4
      ⟨8833, 8849, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_199 :
    pcp035_evBoxOk 4
      ⟨8849, 8865, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_200 :
    pcp035_evBoxOk 4
      ⟨8865, 8881, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_201 :
    pcp035_evBoxOk 4
      ⟨8881, 8897, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_202 :
    pcp035_evBoxOk 4
      ⟨8897, 8913, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_203 :
    pcp035_evBoxOk 4
      ⟨8913, 8929, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_204 :
    pcp035_evBoxOk 4
      ⟨8929, 8945, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_205 :
    pcp035_evBoxOk 4
      ⟨8945, 8961, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_206 :
    pcp035_evBoxOk 4
      ⟨8961, 8977, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_207 :
    pcp035_evBoxOk 4
      ⟨8977, 8993, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_208 :
    pcp035_evBoxOk 4
      ⟨8993, 9009, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_209 :
    pcp035_evBoxOk 4
      ⟨9009, 9025, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_210 :
    pcp035_evBoxOk 4
      ⟨9025, 9041, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_211 :
    pcp035_evBoxOk 4
      ⟨9041, 9057, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_212 :
    pcp035_evBoxOk 4
      ⟨9057, 9073, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_213 :
    pcp035_evBoxOk 4
      ⟨9073, 9089, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_214 :
    pcp035_evBoxOk 4
      ⟨9089, 9105, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_215 :
    pcp035_evBoxOk 4
      ⟨9105, 9121, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_216 :
    pcp035_evBoxOk 4
      ⟨9121, 9137, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_217 :
    pcp035_evBoxOk 4
      ⟨9137, 9153, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_218 :
    pcp035_evBoxOk 4
      ⟨9153, 9169, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_219 :
    pcp035_evBoxOk 4
      ⟨9169, 9185, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_220 :
    pcp035_evBoxOk 4
      ⟨9185, 9201, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_221 :
    pcp035_evBoxOk 4
      ⟨9201, 9217, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_222 :
    pcp035_evBoxOk 4
      ⟨9217, 9233, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_223 :
    pcp035_evBoxOk 4
      ⟨9233, 9249, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_224 :
    pcp035_evBoxOk 4
      ⟨9249, 9265, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_225 :
    pcp035_evBoxOk 4
      ⟨9265, 9281, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_226 :
    pcp035_evBoxOk 4
      ⟨9281, 9297, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_227 :
    pcp035_evBoxOk 4
      ⟨9297, 9313, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_228 :
    pcp035_evBoxOk 4
      ⟨9313, 9329, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_229 :
    pcp035_evBoxOk 4
      ⟨9329, 9345, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_230 :
    pcp035_evBoxOk 4
      ⟨9345, 9361, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_231 :
    pcp035_evBoxOk 4
      ⟨9361, 9377, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_232 :
    pcp035_evBoxOk 4
      ⟨9377, 9393, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_233 :
    pcp035_evBoxOk 4
      ⟨9393, 9409, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_234 :
    pcp035_evBoxOk 4
      ⟨9409, 9425, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_235 :
    pcp035_evBoxOk 4
      ⟨9425, 9441, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_236 :
    pcp035_evBoxOk 4
      ⟨9441, 9457, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_237 :
    pcp035_evBoxOk 4
      ⟨9457, 9473, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_238 :
    pcp035_evBoxOk 4
      ⟨9473, 9489, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_239 :
    pcp035_evBoxOk 4
      ⟨9489, 9505, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_240 :
    pcp035_evBoxOk 4
      ⟨9505, 9521, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_241 :
    pcp035_evBoxOk 4
      ⟨9521, 9537, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_242 :
    pcp035_evBoxOk 4
      ⟨9537, 9553, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_243 :
    pcp035_evBoxOk 4
      ⟨9553, 9569, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_244 :
    pcp035_evBoxOk 4
      ⟨9569, 9585, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_245 :
    pcp035_evBoxOk 4
      ⟨9585, 9601, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_246 :
    pcp035_evBoxOk 4
      ⟨9601, 9617, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_247 :
    pcp035_evBoxOk 4
      ⟨9617, 9633, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_248 :
    pcp035_evBoxOk 4
      ⟨9633, 9649, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_249 :
    pcp035_evBoxOk 4
      ⟨9649, 9665, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_250 :
    pcp035_evBoxOk 4
      ⟨9665, 9681, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_251 :
    pcp035_evBoxOk 4
      ⟨9681, 9697, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_252 :
    pcp035_evBoxOk 4
      ⟨9697, 9713, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_253 :
    pcp035_evBoxOk 4
      ⟨9713, 9729, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_254 :
    pcp035_evBoxOk 4
      ⟨9729, 9745, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_255 :
    pcp035_evBoxOk 4
      ⟨9745, 9777, 1024, 20, 8, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_256 :
    pcp035_evBoxOk 4
      ⟨9777, 9809, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_257 :
    pcp035_evBoxOk 4
      ⟨9809, 9841, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_258 :
    pcp035_evBoxOk 4
      ⟨9841, 9873, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_259 :
    pcp035_evBoxOk 4
      ⟨9873, 9905, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_260 :
    pcp035_evBoxOk 4
      ⟨9905, 9937, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_261 :
    pcp035_evBoxOk 4
      ⟨9937, 9969, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_262 :
    pcp035_evBoxOk 4
      ⟨9969, 10001, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_263 :
    pcp035_evBoxOk 4
      ⟨10001, 10033, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_264 :
    pcp035_evBoxOk 4
      ⟨10033, 10065, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_265 :
    pcp035_evBoxOk 4
      ⟨10065, 10097, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_266 :
    pcp035_evBoxOk 4
      ⟨10097, 10129, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_267 :
    pcp035_evBoxOk 4
      ⟨10129, 10161, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_268 :
    pcp035_evBoxOk 4
      ⟨10161, 10193, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_269 :
    pcp035_evBoxOk 4
      ⟨10193, 10225, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_270 :
    pcp035_evBoxOk 4
      ⟨10225, 10257, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_271 :
    pcp035_evBoxOk 4
      ⟨10257, 10289, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_272 :
    pcp035_evBoxOk 4
      ⟨10289, 10321, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_273 :
    pcp035_evBoxOk 4
      ⟨10321, 10353, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_274 :
    pcp035_evBoxOk 4
      ⟨10353, 10385, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_275 :
    pcp035_evBoxOk 4
      ⟨10385, 10417, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_276 :
    pcp035_evBoxOk 4
      ⟨10417, 10449, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_277 :
    pcp035_evBoxOk 4
      ⟨10449, 10481, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_278 :
    pcp035_evBoxOk 4
      ⟨10481, 10513, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_279 :
    pcp035_evBoxOk 4
      ⟨10513, 10545, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_280 :
    pcp035_evBoxOk 4
      ⟨10545, 10577, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_281 :
    pcp035_evBoxOk 4
      ⟨10577, 10609, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_282 :
    pcp035_evBoxOk 4
      ⟨10609, 10641, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_283 :
    pcp035_evBoxOk 4
      ⟨10641, 10673, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_284 :
    pcp035_evBoxOk 4
      ⟨10673, 10705, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_285 :
    pcp035_evBoxOk 4
      ⟨10705, 10737, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_286 :
    pcp035_evBoxOk 4
      ⟨10737, 10769, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_287 :
    pcp035_evBoxOk 4
      ⟨10769, 10801, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_288 :
    pcp035_evBoxOk 4
      ⟨10801, 10833, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_289 :
    pcp035_evBoxOk 4
      ⟨10833, 10865, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_290 :
    pcp035_evBoxOk 4
      ⟨10865, 10897, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_291 :
    pcp035_evBoxOk 4
      ⟨10897, 10929, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_292 :
    pcp035_evBoxOk 4
      ⟨10929, 10961, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_293 :
    pcp035_evBoxOk 4
      ⟨10961, 10993, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_294 :
    pcp035_evBoxOk 4
      ⟨10993, 11025, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_295 :
    pcp035_evBoxOk 4
      ⟨11025, 11057, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_296 :
    pcp035_evBoxOk 4
      ⟨11057, 11089, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_297 :
    pcp035_evBoxOk 4
      ⟨11089, 11153, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_298 :
    pcp035_evBoxOk 4
      ⟨11153, 11217, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_299 :
    pcp035_evBoxOk 4
      ⟨11217, 11281, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_300 :
    pcp035_evBoxOk 4
      ⟨11281, 11345, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_301 :
    pcp035_evBoxOk 4
      ⟨11345, 11409, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_302 :
    pcp035_evBoxOk 4
      ⟨11409, 11473, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_303 :
    pcp035_evBoxOk 4
      ⟨11473, 11537, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_304 :
    pcp035_evBoxOk 4
      ⟨11537, 11601, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_305 :
    pcp035_evBoxOk 4
      ⟨11601, 11665, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_306 :
    pcp035_evBoxOk 4
      ⟨11665, 11729, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_307 :
    pcp035_evBoxOk 4
      ⟨11729, 11793, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_308 :
    pcp035_evBoxOk 4
      ⟨11793, 11857, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_309 :
    pcp035_evBoxOk 4
      ⟨11857, 11921, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_310 :
    pcp035_evBoxOk 4
      ⟨11921, 11985, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_311 :
    pcp035_evBoxOk 4
      ⟨11985, 12049, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_312 :
    pcp035_evBoxOk 4
      ⟨12049, 12113, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_313 :
    pcp035_evBoxOk 4
      ⟨12113, 12177, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_314 :
    pcp035_evBoxOk 4
      ⟨12177, 12241, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_315 :
    pcp035_evBoxOk 4
      ⟨12241, 12305, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_316 :
    pcp035_evBoxOk 4
      ⟨12305, 12369, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_317 :
    pcp035_evBoxOk 4
      ⟨12369, 12433, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_318 :
    pcp035_evBoxOk 4
      ⟨12433, 12497, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_319 :
    pcp035_evBoxOk 4
      ⟨12497, 12561, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_320 :
    pcp035_evBoxOk 4
      ⟨12561, 12689, 1024, 18, 6, 2⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_321 :
    pcp035_evBoxOk 4
      ⟨12689, 12817, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_322 :
    pcp035_evBoxOk 4
      ⟨12817, 12945, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_323 :
    pcp035_evBoxOk 4
      ⟨12945, 13073, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_324 :
    pcp035_evBoxOk 4
      ⟨13073, 13201, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_325 :
    pcp035_evBoxOk 4
      ⟨13201, 13329, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_326 :
    pcp035_evBoxOk 4
      ⟨13329, 13457, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_327 :
    pcp035_evBoxOk 4
      ⟨13457, 13585, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_328 :
    pcp035_evBoxOk 4
      ⟨13585, 13713, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_329 :
    pcp035_evBoxOk 4
      ⟨13713, 13841, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_330 :
    pcp035_evBoxOk 4
      ⟨13841, 13969, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_331 :
    pcp035_evBoxOk 4
      ⟨13969, 14097, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_332 :
    pcp035_evBoxOk 4
      ⟨14097, 14225, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_333 :
    pcp035_evBoxOk 4
      ⟨14225, 14353, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_334 :
    pcp035_evBoxOk 4
      ⟨14353, 14481, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_335 :
    pcp035_evBoxOk 4
      ⟨14481, 14609, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_336 :
    pcp035_evBoxOk 4
      ⟨14609, 14737, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_337 :
    pcp035_evBoxOk 4
      ⟨14737, 14865, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_338 :
    pcp035_evBoxOk 4
      ⟨14865, 14993, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_339 :
    pcp035_evBoxOk 4
      ⟨14993, 15121, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_340 :
    pcp035_evBoxOk 4
      ⟨15121, 15249, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_341 :
    pcp035_evBoxOk 4
      ⟨15249, 15377, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_342 :
    pcp035_evBoxOk 4
      ⟨15377, 15633, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_343 :
    pcp035_evBoxOk 4
      ⟨15633, 15889, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_344 :
    pcp035_evBoxOk 4
      ⟨15889, 16145, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_345 :
    pcp035_evBoxOk 4
      ⟨16145, 16401, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_346 :
    pcp035_evBoxOk 4
      ⟨16401, 16657, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_347 :
    pcp035_evBoxOk 4
      ⟨16657, 16913, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_348 :
    pcp035_evBoxOk 4
      ⟨16913, 17169, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_349 :
    pcp035_evBoxOk 4
      ⟨17169, 17425, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_350 :
    pcp035_evBoxOk 4
      ⟨17425, 17681, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_351 :
    pcp035_evBoxOk 4
      ⟨17681, 17937, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_352 :
    pcp035_evBoxOk 4
      ⟨17937, 18193, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_353 :
    pcp035_evBoxOk 4
      ⟨18193, 18449, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_354 :
    pcp035_evBoxOk 4
      ⟨18449, 18705, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_355 :
    pcp035_evBoxOk 4
      ⟨18705, 18961, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_356 :
    pcp035_evBoxOk 4
      ⟨18961, 19217, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_357 :
    pcp035_evBoxOk 4
      ⟨19217, 19473, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_358 :
    pcp035_evBoxOk 4
      ⟨19473, 19729, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_359 :
    pcp035_evBoxOk 4
      ⟨19729, 19985, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_360 :
    pcp035_evBoxOk 4
      ⟨19985, 20241, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_361 :
    pcp035_evBoxOk 4
      ⟨20241, 20497, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_362 :
    pcp035_evBoxOk 4
      ⟨20497, 20753, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_363 :
    pcp035_evBoxOk 4
      ⟨20753, 21265, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_364 :
    pcp035_evBoxOk 4
      ⟨21265, 21777, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_365 :
    pcp035_evBoxOk 4
      ⟨21777, 22289, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_366 :
    pcp035_evBoxOk 4
      ⟨22289, 22801, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_367 :
    pcp035_evBoxOk 4
      ⟨22801, 23313, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_368 :
    pcp035_evBoxOk 4
      ⟨23313, 23825, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_369 :
    pcp035_evBoxOk 4
      ⟨23825, 24337, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_370 :
    pcp035_evBoxOk 4
      ⟨24337, 24849, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_371 :
    pcp035_evBoxOk 4
      ⟨24849, 25361, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_372 :
    pcp035_evBoxOk 4
      ⟨25361, 25873, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_373 :
    pcp035_evBoxOk 4
      ⟨25873, 26385, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_374 :
    pcp035_evBoxOk 4
      ⟨26385, 26897, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_375 :
    pcp035_evBoxOk 4
      ⟨26897, 27409, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_376 :
    pcp035_evBoxOk 4
      ⟨27409, 27921, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_377 :
    pcp035_evBoxOk 4
      ⟨27921, 28433, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_378 :
    pcp035_evBoxOk 4
      ⟨28433, 28945, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_379 :
    pcp035_evBoxOk 4
      ⟨28945, 29457, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_380 :
    pcp035_evBoxOk 4
      ⟨29457, 29969, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_381 :
    pcp035_evBoxOk 4
      ⟨29969, 30481, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_382 :
    pcp035_evBoxOk 4
      ⟨30481, 30993, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_383 :
    pcp035_evBoxOk 4
      ⟨30993, 31505, 1024, 9, 2, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_384 :
    pcp035_evBoxOk 4
      ⟨31505, 32529, 1024, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_385 :
    pcp035_evBoxOk 4
      ⟨32529, 33553, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_386 :
    pcp035_evBoxOk 4
      ⟨33553, 34577, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_387 :
    pcp035_evBoxOk 4
      ⟨34577, 35601, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_388 :
    pcp035_evBoxOk 4
      ⟨35601, 36625, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_389 :
    pcp035_evBoxOk 4
      ⟨36625, 37649, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_390 :
    pcp035_evBoxOk 4
      ⟨37649, 38673, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_391 :
    pcp035_evBoxOk 4
      ⟨38673, 39697, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_392 :
    pcp035_evBoxOk 4
      ⟨39697, 40721, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_393 :
    pcp035_evBoxOk 4
      ⟨40721, 41745, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_394 :
    pcp035_evBoxOk 4
      ⟨41745, 42769, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_395 :
    pcp035_evBoxOk 4
      ⟨42769, 43793, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_396 :
    pcp035_evBoxOk 4
      ⟨43793, 44817, 1024, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_397 :
    pcp035_evBoxOk 4
      ⟨44817, 45841, 1024, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_398 :
    pcp035_evBoxOk 4
      ⟨45841, 46865, 1024, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_399 :
    pcp035_evBoxOk 4
      ⟨46865, 47889, 1024, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp035_ev4_s1_400 :
    pcp035_evBoxOk 4
      ⟨47889, 49152, 1024, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp035_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5419, 5421, 1024, 26, 8, 1⟩, ⟨5421, 5425, 1024, 26, 7, 2⟩, ⟨5425, 5433, 1024, 22, 7, 2⟩,
   ⟨5433, 5441, 1024, 22, 7, 2⟩, ⟨5441, 5449, 1024, 22, 7, 1⟩, ⟨5449, 5457, 1024, 22, 7, 1⟩,
   ⟨5457, 5473, 1024, 22, 8, 2⟩, ⟨5473, 5489, 1024, 22, 7, 2⟩, ⟨5489, 5505, 1024, 22, 7, 1⟩,
   ⟨5505, 5521, 1024, 22, 7, 1⟩, ⟨5521, 5537, 1024, 22, 6, 1⟩, ⟨5537, 5553, 1024, 22, 6, 1⟩,
   ⟨5553, 5569, 1024, 22, 6, 1⟩, ⟨5569, 5585, 1024, 22, 6, 1⟩, ⟨5585, 5601, 1024, 22, 6, 1⟩,
   ⟨5601, 5617, 1024, 22, 6, 1⟩, ⟨5617, 5633, 1024, 22, 6, 1⟩, ⟨5633, 5665, 1024, 22, 7, 2⟩,
   ⟨5665, 5697, 1024, 22, 7, 1⟩, ⟨5697, 5729, 1024, 22, 6, 1⟩, ⟨5729, 5761, 1024, 22, 6, 1⟩,
   ⟨5761, 5793, 1024, 22, 6, 1⟩, ⟨5793, 5825, 1024, 22, 6, 1⟩, ⟨5825, 5857, 1024, 22, 6, 1⟩,
   ⟨5857, 5889, 1024, 22, 6, 1⟩, ⟨5889, 5921, 1024, 22, 6, 1⟩, ⟨5921, 5953, 1024, 22, 6, 1⟩,
   ⟨5953, 5985, 1024, 22, 6, 1⟩, ⟨5985, 6017, 1024, 22, 6, 1⟩, ⟨6017, 6049, 1024, 22, 6, 1⟩,
   ⟨6049, 6081, 1024, 22, 6, 1⟩, ⟨6081, 6113, 1024, 22, 6, 1⟩, ⟨6113, 6145, 1024, 22, 7, 1⟩,
   ⟨6145, 6177, 1024, 21, 6, 2⟩, ⟨6177, 6209, 1024, 21, 7, 2⟩, ⟨6209, 6241, 1024, 21, 7, 2⟩,
   ⟨6241, 6257, 1024, 21, 6, 1⟩, ⟨6257, 6273, 1024, 21, 6, 1⟩, ⟨6273, 6289, 1024, 21, 6, 1⟩,
   ⟨6289, 6305, 1024, 21, 6, 1⟩, ⟨6305, 6321, 1024, 21, 6, 1⟩, ⟨6321, 6337, 1024, 21, 6, 1⟩,
   ⟨6337, 6353, 1024, 21, 6, 1⟩, ⟨6353, 6369, 1024, 21, 6, 1⟩, ⟨6369, 6385, 1024, 21, 6, 1⟩,
   ⟨6385, 6401, 1024, 21, 6, 1⟩, ⟨6401, 6417, 1024, 21, 6, 1⟩, ⟨6417, 6433, 1024, 21, 6, 1⟩,
   ⟨6433, 6449, 1024, 21, 6, 1⟩, ⟨6449, 6465, 1024, 21, 6, 1⟩, ⟨6465, 6481, 1024, 21, 6, 1⟩,
   ⟨6481, 6497, 1024, 21, 6, 1⟩, ⟨6497, 6513, 1024, 21, 6, 1⟩, ⟨6513, 6529, 1024, 21, 6, 1⟩,
   ⟨6529, 6545, 1024, 21, 6, 1⟩, ⟨6545, 6561, 1024, 21, 6, 1⟩, ⟨6561, 6577, 1024, 21, 6, 1⟩,
   ⟨6577, 6593, 1024, 21, 6, 1⟩, ⟨6593, 6609, 1024, 21, 6, 1⟩, ⟨6609, 6625, 1024, 21, 6, 1⟩]
def pcp035_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨6625, 6641, 1024, 21, 6, 1⟩, ⟨6641, 6657, 1024, 21, 6, 1⟩, ⟨6657, 6673, 1024, 21, 6, 1⟩,
   ⟨6673, 6689, 1024, 21, 6, 1⟩, ⟨6689, 6705, 1024, 21, 6, 1⟩, ⟨6705, 6721, 1024, 21, 6, 1⟩,
   ⟨6721, 6737, 1024, 21, 6, 1⟩, ⟨6737, 6753, 1024, 21, 6, 1⟩, ⟨6753, 6769, 1024, 21, 6, 1⟩,
   ⟨6769, 6785, 1024, 21, 6, 1⟩, ⟨6785, 6801, 1024, 21, 6, 1⟩, ⟨6801, 6817, 1024, 21, 6, 1⟩,
   ⟨6817, 6833, 1024, 21, 6, 1⟩, ⟨6833, 6849, 1024, 21, 6, 1⟩, ⟨6849, 6865, 1024, 21, 6, 1⟩,
   ⟨6865, 6881, 1024, 21, 6, 1⟩, ⟨6881, 6897, 1024, 21, 6, 1⟩, ⟨6897, 6913, 1024, 21, 6, 1⟩,
   ⟨6913, 6929, 1024, 21, 6, 1⟩, ⟨6929, 6945, 1024, 21, 6, 1⟩, ⟨6945, 6961, 1024, 21, 6, 1⟩,
   ⟨6961, 6977, 1024, 21, 6, 1⟩, ⟨6977, 6993, 1024, 21, 6, 1⟩, ⟨6993, 7009, 1024, 21, 6, 1⟩,
   ⟨7009, 7025, 1024, 21, 6, 1⟩, ⟨7025, 7041, 1024, 21, 6, 1⟩, ⟨7041, 7057, 1024, 21, 6, 1⟩,
   ⟨7057, 7073, 1024, 21, 6, 1⟩, ⟨7073, 7089, 1024, 21, 6, 1⟩, ⟨7089, 7105, 1024, 21, 6, 1⟩,
   ⟨7105, 7121, 1024, 21, 6, 1⟩, ⟨7121, 7137, 1024, 21, 6, 1⟩, ⟨7137, 7153, 1024, 21, 6, 1⟩,
   ⟨7153, 7169, 1024, 21, 6, 1⟩, ⟨7169, 7185, 1024, 21, 6, 1⟩, ⟨7185, 7201, 1024, 21, 6, 1⟩,
   ⟨7201, 7217, 1024, 21, 6, 1⟩, ⟨7217, 7233, 1024, 21, 6, 1⟩, ⟨7233, 7249, 1024, 21, 6, 1⟩,
   ⟨7249, 7265, 1024, 21, 6, 1⟩, ⟨7265, 7281, 1024, 21, 6, 1⟩, ⟨7281, 7297, 1024, 21, 6, 1⟩,
   ⟨7297, 7313, 1024, 21, 6, 1⟩, ⟨7313, 7329, 1024, 21, 7, 1⟩, ⟨7329, 7345, 1024, 21, 7, 1⟩,
   ⟨7345, 7361, 1024, 21, 7, 1⟩, ⟨7361, 7377, 1024, 21, 7, 1⟩, ⟨7377, 7393, 1024, 21, 7, 1⟩,
   ⟨7393, 7409, 1024, 21, 7, 1⟩, ⟨7409, 7425, 1024, 21, 7, 1⟩, ⟨7425, 7441, 1024, 21, 7, 1⟩,
   ⟨7441, 7457, 1024, 21, 7, 1⟩, ⟨7457, 7473, 1024, 21, 7, 1⟩, ⟨7473, 7489, 1024, 21, 7, 1⟩,
   ⟨7489, 7505, 1024, 21, 7, 1⟩, ⟨7505, 7521, 1024, 21, 7, 1⟩, ⟨7521, 7537, 1024, 21, 7, 1⟩,
   ⟨7537, 7553, 1024, 21, 7, 1⟩, ⟨7553, 7569, 1024, 21, 7, 1⟩, ⟨7569, 7585, 1024, 21, 7, 1⟩]
def pcp035_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨7585, 7601, 1024, 21, 7, 1⟩, ⟨7601, 7617, 1024, 21, 7, 1⟩, ⟨7617, 7633, 1024, 21, 7, 1⟩,
   ⟨7633, 7649, 1024, 21, 7, 1⟩, ⟨7649, 7665, 1024, 21, 7, 1⟩, ⟨7665, 7681, 1024, 21, 7, 1⟩,
   ⟨7681, 7697, 1024, 21, 7, 1⟩, ⟨7697, 7713, 1024, 21, 7, 1⟩, ⟨7713, 7729, 1024, 21, 7, 1⟩,
   ⟨7729, 7745, 1024, 21, 7, 1⟩, ⟨7745, 7761, 1024, 21, 7, 1⟩, ⟨7761, 7777, 1024, 21, 7, 1⟩,
   ⟨7777, 7793, 1024, 21, 7, 1⟩, ⟨7793, 7809, 1024, 21, 7, 1⟩, ⟨7809, 7825, 1024, 21, 7, 1⟩,
   ⟨7825, 7841, 1024, 21, 7, 1⟩, ⟨7841, 7857, 1024, 21, 7, 1⟩, ⟨7857, 7873, 1024, 21, 7, 1⟩,
   ⟨7873, 7889, 1024, 21, 7, 1⟩, ⟨7889, 7905, 1024, 21, 7, 1⟩, ⟨7905, 7921, 1024, 21, 7, 1⟩,
   ⟨7921, 7937, 1024, 21, 7, 1⟩, ⟨7937, 7953, 1024, 21, 7, 1⟩, ⟨7953, 7969, 1024, 21, 7, 1⟩,
   ⟨7969, 7985, 1024, 21, 7, 1⟩, ⟨7985, 8001, 1024, 21, 7, 1⟩, ⟨8001, 8017, 1024, 21, 6, 1⟩,
   ⟨8017, 8033, 1024, 21, 6, 1⟩, ⟨8033, 8049, 1024, 21, 6, 1⟩, ⟨8049, 8065, 1024, 21, 6, 1⟩,
   ⟨8065, 8081, 1024, 21, 6, 1⟩, ⟨8081, 8097, 1024, 21, 6, 1⟩, ⟨8097, 8113, 1024, 21, 6, 1⟩,
   ⟨8113, 8129, 1024, 21, 6, 1⟩, ⟨8129, 8145, 1024, 21, 6, 1⟩, ⟨8145, 8161, 1024, 21, 6, 1⟩,
   ⟨8161, 8177, 1024, 21, 6, 1⟩, ⟨8177, 8193, 1024, 21, 6, 1⟩, ⟨8193, 8209, 1024, 20, 6, 1⟩,
   ⟨8209, 8225, 1024, 20, 6, 1⟩, ⟨8225, 8241, 1024, 20, 6, 1⟩, ⟨8241, 8257, 1024, 20, 6, 1⟩,
   ⟨8257, 8273, 1024, 20, 6, 1⟩, ⟨8273, 8289, 1024, 20, 6, 1⟩, ⟨8289, 8305, 1024, 20, 6, 1⟩,
   ⟨8305, 8321, 1024, 20, 6, 1⟩, ⟨8321, 8337, 1024, 20, 6, 1⟩, ⟨8337, 8353, 1024, 20, 6, 1⟩,
   ⟨8353, 8369, 1024, 20, 6, 1⟩, ⟨8369, 8385, 1024, 20, 6, 1⟩, ⟨8385, 8401, 1024, 20, 6, 1⟩,
   ⟨8401, 8417, 1024, 20, 6, 1⟩, ⟨8417, 8433, 1024, 20, 6, 1⟩, ⟨8433, 8449, 1024, 20, 6, 1⟩,
   ⟨8449, 8465, 1024, 20, 6, 1⟩, ⟨8465, 8481, 1024, 20, 6, 1⟩, ⟨8481, 8497, 1024, 20, 6, 1⟩,
   ⟨8497, 8513, 1024, 20, 6, 1⟩, ⟨8513, 8529, 1024, 20, 6, 1⟩, ⟨8529, 8545, 1024, 20, 6, 1⟩]
def pcp035_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨8545, 8561, 1024, 20, 6, 1⟩, ⟨8561, 8577, 1024, 20, 6, 1⟩, ⟨8577, 8593, 1024, 20, 6, 1⟩,
   ⟨8593, 8609, 1024, 20, 6, 1⟩, ⟨8609, 8625, 1024, 20, 6, 1⟩, ⟨8625, 8641, 1024, 20, 6, 1⟩,
   ⟨8641, 8657, 1024, 20, 6, 1⟩, ⟨8657, 8673, 1024, 20, 6, 1⟩, ⟨8673, 8689, 1024, 20, 6, 1⟩,
   ⟨8689, 8705, 1024, 20, 6, 1⟩, ⟨8705, 8721, 1024, 20, 6, 1⟩, ⟨8721, 8737, 1024, 20, 6, 1⟩,
   ⟨8737, 8753, 1024, 20, 6, 1⟩, ⟨8753, 8769, 1024, 20, 6, 1⟩, ⟨8769, 8785, 1024, 20, 6, 1⟩,
   ⟨8785, 8801, 1024, 20, 6, 1⟩, ⟨8801, 8817, 1024, 20, 6, 1⟩, ⟨8817, 8833, 1024, 20, 6, 1⟩,
   ⟨8833, 8849, 1024, 20, 6, 1⟩, ⟨8849, 8865, 1024, 20, 6, 1⟩, ⟨8865, 8881, 1024, 20, 6, 1⟩,
   ⟨8881, 8897, 1024, 20, 6, 1⟩, ⟨8897, 8913, 1024, 20, 6, 1⟩, ⟨8913, 8929, 1024, 20, 6, 1⟩,
   ⟨8929, 8945, 1024, 20, 6, 1⟩, ⟨8945, 8961, 1024, 20, 6, 1⟩, ⟨8961, 8977, 1024, 20, 6, 1⟩,
   ⟨8977, 8993, 1024, 20, 6, 1⟩, ⟨8993, 9009, 1024, 20, 6, 1⟩, ⟨9009, 9025, 1024, 20, 6, 1⟩,
   ⟨9025, 9041, 1024, 20, 6, 1⟩, ⟨9041, 9057, 1024, 20, 6, 1⟩, ⟨9057, 9073, 1024, 20, 6, 1⟩,
   ⟨9073, 9089, 1024, 20, 6, 1⟩, ⟨9089, 9105, 1024, 20, 6, 1⟩, ⟨9105, 9121, 1024, 20, 6, 1⟩,
   ⟨9121, 9137, 1024, 20, 6, 1⟩, ⟨9137, 9153, 1024, 20, 6, 1⟩, ⟨9153, 9169, 1024, 20, 6, 1⟩,
   ⟨9169, 9185, 1024, 20, 6, 1⟩, ⟨9185, 9201, 1024, 20, 6, 1⟩, ⟨9201, 9217, 1024, 20, 6, 1⟩,
   ⟨9217, 9233, 1024, 20, 6, 1⟩, ⟨9233, 9249, 1024, 20, 6, 1⟩, ⟨9249, 9265, 1024, 20, 6, 1⟩,
   ⟨9265, 9281, 1024, 20, 6, 1⟩, ⟨9281, 9297, 1024, 20, 6, 1⟩, ⟨9297, 9313, 1024, 20, 6, 1⟩,
   ⟨9313, 9329, 1024, 20, 6, 1⟩, ⟨9329, 9345, 1024, 20, 6, 1⟩, ⟨9345, 9361, 1024, 20, 6, 1⟩,
   ⟨9361, 9377, 1024, 20, 6, 1⟩, ⟨9377, 9393, 1024, 20, 6, 1⟩, ⟨9393, 9409, 1024, 20, 6, 1⟩,
   ⟨9409, 9425, 1024, 20, 6, 1⟩, ⟨9425, 9441, 1024, 20, 6, 1⟩, ⟨9441, 9457, 1024, 20, 6, 1⟩,
   ⟨9457, 9473, 1024, 20, 6, 1⟩, ⟨9473, 9489, 1024, 20, 6, 1⟩, ⟨9489, 9505, 1024, 20, 6, 1⟩]
def pcp035_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨9505, 9521, 1024, 20, 6, 1⟩, ⟨9521, 9537, 1024, 20, 6, 1⟩, ⟨9537, 9553, 1024, 20, 6, 1⟩,
   ⟨9553, 9569, 1024, 20, 6, 1⟩, ⟨9569, 9585, 1024, 20, 6, 1⟩, ⟨9585, 9601, 1024, 20, 6, 1⟩,
   ⟨9601, 9617, 1024, 20, 6, 1⟩, ⟨9617, 9633, 1024, 20, 6, 1⟩, ⟨9633, 9649, 1024, 20, 6, 1⟩,
   ⟨9649, 9665, 1024, 20, 6, 1⟩, ⟨9665, 9681, 1024, 20, 6, 1⟩, ⟨9681, 9697, 1024, 20, 5, 1⟩,
   ⟨9697, 9713, 1024, 20, 5, 1⟩, ⟨9713, 9729, 1024, 20, 5, 1⟩, ⟨9729, 9745, 1024, 20, 5, 1⟩,
   ⟨9745, 9777, 1024, 20, 8, 2⟩, ⟨9777, 9809, 1024, 20, 7, 2⟩, ⟨9809, 9841, 1024, 20, 7, 2⟩,
   ⟨9841, 9873, 1024, 20, 7, 2⟩, ⟨9873, 9905, 1024, 20, 6, 2⟩, ⟨9905, 9937, 1024, 20, 6, 2⟩,
   ⟨9937, 9969, 1024, 20, 6, 2⟩, ⟨9969, 10001, 1024, 20, 6, 2⟩, ⟨10001, 10033, 1024, 20, 6, 2⟩,
   ⟨10033, 10065, 1024, 20, 7, 1⟩, ⟨10065, 10097, 1024, 20, 6, 1⟩, ⟨10097, 10129, 1024, 20, 6, 1⟩,
   ⟨10129, 10161, 1024, 20, 6, 1⟩, ⟨10161, 10193, 1024, 20, 6, 1⟩, ⟨10193, 10225, 1024, 20, 6, 1⟩,
   ⟨10225, 10257, 1024, 20, 6, 1⟩, ⟨10257, 10289, 1024, 19, 6, 1⟩, ⟨10289, 10321, 1024, 19, 6, 1⟩,
   ⟨10321, 10353, 1024, 19, 6, 1⟩, ⟨10353, 10385, 1024, 19, 6, 1⟩, ⟨10385, 10417, 1024, 19, 5, 1⟩,
   ⟨10417, 10449, 1024, 19, 5, 1⟩, ⟨10449, 10481, 1024, 19, 5, 1⟩, ⟨10481, 10513, 1024, 19, 5, 1⟩,
   ⟨10513, 10545, 1024, 19, 5, 1⟩, ⟨10545, 10577, 1024, 19, 5, 1⟩, ⟨10577, 10609, 1024, 19, 5, 1⟩,
   ⟨10609, 10641, 1024, 19, 5, 1⟩, ⟨10641, 10673, 1024, 19, 5, 1⟩, ⟨10673, 10705, 1024, 19, 5, 1⟩,
   ⟨10705, 10737, 1024, 19, 5, 1⟩, ⟨10737, 10769, 1024, 19, 5, 1⟩, ⟨10769, 10801, 1024, 19, 5, 1⟩,
   ⟨10801, 10833, 1024, 19, 5, 1⟩, ⟨10833, 10865, 1024, 19, 5, 1⟩, ⟨10865, 10897, 1024, 19, 5, 1⟩,
   ⟨10897, 10929, 1024, 19, 5, 1⟩, ⟨10929, 10961, 1024, 19, 5, 1⟩, ⟨10961, 10993, 1024, 19, 5, 1⟩,
   ⟨10993, 11025, 1024, 19, 5, 1⟩, ⟨11025, 11057, 1024, 19, 5, 1⟩, ⟨11057, 11089, 1024, 19, 5, 1⟩,
   ⟨11089, 11153, 1024, 19, 6, 2⟩, ⟨11153, 11217, 1024, 19, 6, 1⟩, ⟨11217, 11281, 1024, 19, 5, 1⟩]
def pcp035_ev4_s1_boxes_c5 : List EvenFastBox :=
  [⟨11281, 11345, 1024, 19, 5, 1⟩, ⟨11345, 11409, 1024, 19, 5, 1⟩, ⟨11409, 11473, 1024, 19, 5, 1⟩,
   ⟨11473, 11537, 1024, 19, 5, 1⟩, ⟨11537, 11601, 1024, 19, 5, 1⟩, ⟨11601, 11665, 1024, 19, 5, 1⟩,
   ⟨11665, 11729, 1024, 19, 5, 1⟩, ⟨11729, 11793, 1024, 19, 4, 1⟩, ⟨11793, 11857, 1024, 19, 4, 1⟩,
   ⟨11857, 11921, 1024, 19, 4, 1⟩, ⟨11921, 11985, 1024, 19, 4, 1⟩, ⟨11985, 12049, 1024, 19, 4, 1⟩,
   ⟨12049, 12113, 1024, 19, 4, 1⟩, ⟨12113, 12177, 1024, 19, 4, 1⟩, ⟨12177, 12241, 1024, 19, 4, 1⟩,
   ⟨12241, 12305, 1024, 19, 4, 1⟩, ⟨12305, 12369, 1024, 18, 4, 1⟩, ⟨12369, 12433, 1024, 18, 4, 1⟩,
   ⟨12433, 12497, 1024, 18, 4, 1⟩, ⟨12497, 12561, 1024, 18, 4, 1⟩, ⟨12561, 12689, 1024, 18, 6, 2⟩,
   ⟨12689, 12817, 1024, 18, 5, 1⟩, ⟨12817, 12945, 1024, 18, 4, 1⟩, ⟨12945, 13073, 1024, 18, 4, 1⟩,
   ⟨13073, 13201, 1024, 18, 4, 1⟩, ⟨13201, 13329, 1024, 18, 4, 1⟩, ⟨13329, 13457, 1024, 18, 4, 1⟩,
   ⟨13457, 13585, 1024, 18, 4, 1⟩, ⟨13585, 13713, 1024, 18, 4, 1⟩, ⟨13713, 13841, 1024, 18, 4, 1⟩,
   ⟨13841, 13969, 1024, 18, 4, 1⟩, ⟨13969, 14097, 1024, 18, 4, 1⟩, ⟨14097, 14225, 1024, 18, 4, 1⟩,
   ⟨14225, 14353, 1024, 18, 4, 1⟩, ⟨14353, 14481, 1024, 17, 4, 1⟩, ⟨14481, 14609, 1024, 17, 4, 1⟩,
   ⟨14609, 14737, 1024, 17, 3, 1⟩, ⟨14737, 14865, 1024, 17, 3, 1⟩, ⟨14865, 14993, 1024, 17, 3, 1⟩,
   ⟨14993, 15121, 1024, 17, 3, 1⟩, ⟨15121, 15249, 1024, 17, 3, 1⟩, ⟨15249, 15377, 1024, 17, 3, 1⟩,
   ⟨15377, 15633, 1024, 17, 4, 1⟩, ⟨15633, 15889, 1024, 17, 4, 1⟩, ⟨15889, 16145, 1024, 17, 4, 1⟩,
   ⟨16145, 16401, 1024, 17, 4, 1⟩, ⟨16401, 16657, 1024, 16, 4, 1⟩, ⟨16657, 16913, 1024, 16, 3, 1⟩,
   ⟨16913, 17169, 1024, 16, 3, 1⟩, ⟨17169, 17425, 1024, 16, 3, 1⟩, ⟨17425, 17681, 1024, 16, 3, 1⟩,
   ⟨17681, 17937, 1024, 16, 3, 1⟩, ⟨17937, 18193, 1024, 16, 3, 1⟩, ⟨18193, 18449, 1024, 16, 3, 1⟩,
   ⟨18449, 18705, 1024, 15, 3, 1⟩, ⟨18705, 18961, 1024, 15, 3, 1⟩, ⟨18961, 19217, 1024, 15, 3, 1⟩,
   ⟨19217, 19473, 1024, 15, 3, 1⟩, ⟨19473, 19729, 1024, 15, 3, 1⟩, ⟨19729, 19985, 1024, 15, 3, 1⟩]
def pcp035_ev4_s1_boxes_c6 : List EvenFastBox :=
  [⟨19985, 20241, 1024, 15, 3, 1⟩, ⟨20241, 20497, 1024, 15, 3, 1⟩, ⟨20497, 20753, 1024, 14, 3, 1⟩,
   ⟨20753, 21265, 1024, 14, 4, 1⟩, ⟨21265, 21777, 1024, 14, 4, 1⟩, ⟨21777, 22289, 1024, 14, 3, 1⟩,
   ⟨22289, 22801, 1024, 14, 3, 1⟩, ⟨22801, 23313, 1024, 13, 3, 1⟩, ⟨23313, 23825, 1024, 13, 3, 1⟩,
   ⟨23825, 24337, 1024, 13, 3, 1⟩, ⟨24337, 24849, 1024, 13, 3, 1⟩, ⟨24849, 25361, 1024, 12, 3, 1⟩,
   ⟨25361, 25873, 1024, 12, 3, 1⟩, ⟨25873, 26385, 1024, 12, 3, 1⟩, ⟨26385, 26897, 1024, 12, 3, 1⟩,
   ⟨26897, 27409, 1024, 11, 3, 1⟩, ⟨27409, 27921, 1024, 11, 3, 1⟩, ⟨27921, 28433, 1024, 11, 3, 1⟩,
   ⟨28433, 28945, 1024, 11, 3, 1⟩, ⟨28945, 29457, 1024, 10, 3, 1⟩, ⟨29457, 29969, 1024, 10, 3, 1⟩,
   ⟨29969, 30481, 1024, 10, 3, 1⟩, ⟨30481, 30993, 1024, 10, 3, 1⟩, ⟨30993, 31505, 1024, 9, 2, 1⟩,
   ⟨31505, 32529, 1024, 9, 4, 1⟩, ⟨32529, 33553, 1024, 9, 3, 1⟩, ⟨33553, 34577, 1024, 8, 3, 1⟩,
   ⟨34577, 35601, 1024, 8, 3, 1⟩, ⟨35601, 36625, 1024, 7, 3, 1⟩, ⟨36625, 37649, 1024, 7, 3, 1⟩,
   ⟨37649, 38673, 1024, 6, 3, 1⟩, ⟨38673, 39697, 1024, 6, 3, 1⟩, ⟨39697, 40721, 1024, 5, 3, 1⟩,
   ⟨40721, 41745, 1024, 5, 3, 1⟩, ⟨41745, 42769, 1024, 4, 3, 1⟩, ⟨42769, 43793, 1024, 4, 3, 1⟩,
   ⟨43793, 44817, 1024, 3, 3, 1⟩, ⟨44817, 45841, 1024, 3, 2, 1⟩, ⟨45841, 46865, 1024, 2, 2, 1⟩,
   ⟨46865, 47889, 1024, 2, 2, 1⟩, ⟨47889, 49152, 1024, 1, 1, 1⟩]
def pcp035_ev4_s1_boxes : List EvenFastBox :=
  pcp035_ev4_s1_boxes_c0 ++ pcp035_ev4_s1_boxes_c1 ++ pcp035_ev4_s1_boxes_c2 ++
  pcp035_ev4_s1_boxes_c3 ++ pcp035_ev4_s1_boxes_c4 ++ pcp035_ev4_s1_boxes_c5 ++
  pcp035_ev4_s1_boxes_c6
private theorem pcp035_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      6625 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      5419 1024 (pcp035_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_59 <|
  hr
private theorem pcp035_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      7585 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      6625 1024 (pcp035_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_119 <|
  hr
private theorem pcp035_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      8545 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      7585 1024 (pcp035_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_179 <|
  hr
private theorem pcp035_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      9505 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      8545 1024 (pcp035_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_239 <|
  hr
private theorem pcp035_ev4_s1_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      11281 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      9505 1024 (pcp035_ev4_s1_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_299 <|
  hr
private theorem pcp035_ev4_s1_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      19985 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      11281 1024 (pcp035_ev4_s1_boxes_c5 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_335 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_336 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_337 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_338 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_339 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_340 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_341 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_342 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_343 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_344 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_345 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_346 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_347 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_348 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_349 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_350 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_351 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_352 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_353 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_354 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_355 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_356 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_357 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_358 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_359 <|
  hr
private theorem pcp035_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      19985 1024 pcp035_ev4_s1_boxes_c6 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_360 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_361 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_362 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_363 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_364 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_365 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_366 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_367 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_368 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_369 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_370 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_371 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_372 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_373 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_374 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_375 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_376 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_377 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_378 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_379 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_380 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_381 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_382 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_383 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_384 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_385 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_386 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_387 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_388 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_389 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_390 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_391 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_392 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_393 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_394 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_395 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_396 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_397 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_398 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_399 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp035_ev4_s1_400 <|
  checkEvenSegFast_nil (by decide)
theorem pcp035_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp035_m11 pcp035_m12 pcp035_m22
      pcp035_m11Col pcp035_m12Col pcp035_m22Col
      pcp035_hsI pcp035_hσI pcp035_heI
      4 48 1 49152 1024
      5419 1024 pcp035_ev4_s1_boxes = true :=
  pcp035_ev4_s1_ok_s0 <|
  pcp035_ev4_s1_ok_s1 <|
  pcp035_ev4_s1_ok_s2 <|
  pcp035_ev4_s1_ok_s3 <|
  pcp035_ev4_s1_ok_s4 <|
  pcp035_ev4_s1_ok_s5 <|
  pcp035_ev4_s1_ok_last

theorem pcp035_ev4_s1 :
    OnRect 1030 1034 2665 2685 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 4
        5419 1024 49152 1024) :=
  pcp035_evenSeg 4 5419 1024 (by decide) 49152 1024 (by decide)
    pcp035_ev4_s1_boxes rfl pcp035_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
