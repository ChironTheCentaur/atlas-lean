/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_ev4_s0_0 :
    pcp044_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_1 :
    pcp044_evBoxOk 4
      ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_2 :
    pcp044_evBoxOk 4
      ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_3 :
    pcp044_evBoxOk 4
      ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_4 :
    pcp044_evBoxOk 4
      ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_5 :
    pcp044_evBoxOk 4
      ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_6 :
    pcp044_evBoxOk 4
      ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_7 :
    pcp044_evBoxOk 4
      ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_8 :
    pcp044_evBoxOk 4
      ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_9 :
    pcp044_evBoxOk 4
      ⟨657, 659, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_10 :
    pcp044_evBoxOk 4
      ⟨659, 661, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_11 :
    pcp044_evBoxOk 4
      ⟨661, 662, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_12 :
    pcp044_evBoxOk 4
      ⟨662, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_13 :
    pcp044_evBoxOk 4
      ⟨663, 664, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_14 :
    pcp044_evBoxOk 4
      ⟨664, 665, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_15 :
    pcp044_evBoxOk 4
      ⟨665, 666, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_16 :
    pcp044_evBoxOk 4
      ⟨1332, 1333, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_17 :
    pcp044_evBoxOk 4
      ⟨1333, 1334, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_18 :
    pcp044_evBoxOk 4
      ⟨2668, 2669, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s0_19 :
    pcp044_evBoxOk 4
      ⟨5338, 5339, 1024, 26, 8, 2⟩ = true := by
  decide +kernel
def pcp044_ev4_s0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 2⟩, ⟨641, 643, 128, 22, 6, 1⟩, ⟨643, 645, 128, 22, 6, 1⟩,
   ⟨645, 647, 128, 22, 6, 1⟩, ⟨647, 649, 128, 22, 6, 1⟩, ⟨649, 651, 128, 22, 6, 1⟩,
   ⟨651, 653, 128, 22, 6, 1⟩, ⟨653, 655, 128, 22, 6, 1⟩, ⟨655, 657, 128, 22, 6, 1⟩,
   ⟨657, 659, 128, 22, 7, 1⟩, ⟨659, 661, 128, 22, 7, 2⟩, ⟨661, 662, 128, 22, 7, 1⟩,
   ⟨662, 663, 128, 22, 7, 1⟩, ⟨663, 664, 128, 22, 7, 1⟩, ⟨664, 665, 128, 22, 7, 2⟩,
   ⟨665, 666, 128, 22, 8, 2⟩, ⟨1332, 1333, 256, 26, 7, 2⟩, ⟨1333, 1334, 256, 26, 8, 2⟩,
   ⟨2668, 2669, 512, 26, 8, 2⟩, ⟨5338, 5339, 1024, 26, 8, 2⟩]
theorem pcp044_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 5339 1024 640 128 pcp044_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp044_ev4_s0 :
    OnRect 1030 1034 2685 2705 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 4
        640 128 5339 1024) :=
  pcp044_evenSeg 4 640 128 (by decide) 5339 1024 (by decide)
    pcp044_ev4_s0_boxes rfl pcp044_ev4_s0_ok

theorem pcp044_ev4_s1_0 :
    pcp044_evBoxOk 4
      ⟨5451, 5453, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_1 :
    pcp044_evBoxOk 4
      ⟨5453, 5457, 1024, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_2 :
    pcp044_evBoxOk 4
      ⟨5457, 5465, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_3 :
    pcp044_evBoxOk 4
      ⟨5465, 5473, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_4 :
    pcp044_evBoxOk 4
      ⟨5473, 5481, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_5 :
    pcp044_evBoxOk 4
      ⟨5481, 5489, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_6 :
    pcp044_evBoxOk 4
      ⟨5489, 5505, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_7 :
    pcp044_evBoxOk 4
      ⟨5505, 5521, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_8 :
    pcp044_evBoxOk 4
      ⟨5521, 5537, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_9 :
    pcp044_evBoxOk 4
      ⟨5537, 5553, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_10 :
    pcp044_evBoxOk 4
      ⟨5553, 5569, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_11 :
    pcp044_evBoxOk 4
      ⟨5569, 5585, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_12 :
    pcp044_evBoxOk 4
      ⟨5585, 5601, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_13 :
    pcp044_evBoxOk 4
      ⟨5601, 5617, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_14 :
    pcp044_evBoxOk 4
      ⟨5617, 5633, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_15 :
    pcp044_evBoxOk 4
      ⟨5633, 5649, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_16 :
    pcp044_evBoxOk 4
      ⟨5649, 5665, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_17 :
    pcp044_evBoxOk 4
      ⟨5665, 5697, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_18 :
    pcp044_evBoxOk 4
      ⟨5697, 5729, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_19 :
    pcp044_evBoxOk 4
      ⟨5729, 5761, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_20 :
    pcp044_evBoxOk 4
      ⟨5761, 5793, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_21 :
    pcp044_evBoxOk 4
      ⟨5793, 5825, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_22 :
    pcp044_evBoxOk 4
      ⟨5825, 5857, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_23 :
    pcp044_evBoxOk 4
      ⟨5857, 5889, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_24 :
    pcp044_evBoxOk 4
      ⟨5889, 5921, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_25 :
    pcp044_evBoxOk 4
      ⟨5921, 5953, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_26 :
    pcp044_evBoxOk 4
      ⟨5953, 5985, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_27 :
    pcp044_evBoxOk 4
      ⟨5985, 6017, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_28 :
    pcp044_evBoxOk 4
      ⟨6017, 6049, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_29 :
    pcp044_evBoxOk 4
      ⟨6049, 6081, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_30 :
    pcp044_evBoxOk 4
      ⟨6081, 6113, 1024, 22, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_31 :
    pcp044_evBoxOk 4
      ⟨6113, 6145, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_32 :
    pcp044_evBoxOk 4
      ⟨6145, 6177, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_33 :
    pcp044_evBoxOk 4
      ⟨6177, 6193, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_34 :
    pcp044_evBoxOk 4
      ⟨6193, 6209, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_35 :
    pcp044_evBoxOk 4
      ⟨6209, 6225, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_36 :
    pcp044_evBoxOk 4
      ⟨6225, 6241, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_37 :
    pcp044_evBoxOk 4
      ⟨6241, 6257, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_38 :
    pcp044_evBoxOk 4
      ⟨6257, 6273, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_39 :
    pcp044_evBoxOk 4
      ⟨6273, 6289, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_40 :
    pcp044_evBoxOk 4
      ⟨6289, 6305, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_41 :
    pcp044_evBoxOk 4
      ⟨6305, 6321, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_42 :
    pcp044_evBoxOk 4
      ⟨6321, 6337, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_43 :
    pcp044_evBoxOk 4
      ⟨6337, 6353, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_44 :
    pcp044_evBoxOk 4
      ⟨6353, 6369, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_45 :
    pcp044_evBoxOk 4
      ⟨6369, 6385, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_46 :
    pcp044_evBoxOk 4
      ⟨6385, 6401, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_47 :
    pcp044_evBoxOk 4
      ⟨6401, 6417, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_48 :
    pcp044_evBoxOk 4
      ⟨6417, 6433, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_49 :
    pcp044_evBoxOk 4
      ⟨6433, 6449, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_50 :
    pcp044_evBoxOk 4
      ⟨6449, 6465, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_51 :
    pcp044_evBoxOk 4
      ⟨6465, 6481, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_52 :
    pcp044_evBoxOk 4
      ⟨6481, 6497, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_53 :
    pcp044_evBoxOk 4
      ⟨6497, 6513, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_54 :
    pcp044_evBoxOk 4
      ⟨6513, 6529, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_55 :
    pcp044_evBoxOk 4
      ⟨6529, 6545, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_56 :
    pcp044_evBoxOk 4
      ⟨6545, 6561, 1024, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_57 :
    pcp044_evBoxOk 4
      ⟨6561, 6577, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_58 :
    pcp044_evBoxOk 4
      ⟨6577, 6593, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_59 :
    pcp044_evBoxOk 4
      ⟨6593, 6609, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_60 :
    pcp044_evBoxOk 4
      ⟨6609, 6625, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_61 :
    pcp044_evBoxOk 4
      ⟨6625, 6641, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_62 :
    pcp044_evBoxOk 4
      ⟨6641, 6657, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_63 :
    pcp044_evBoxOk 4
      ⟨6657, 6673, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_64 :
    pcp044_evBoxOk 4
      ⟨6673, 6689, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_65 :
    pcp044_evBoxOk 4
      ⟨6689, 6705, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_66 :
    pcp044_evBoxOk 4
      ⟨6705, 6721, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_67 :
    pcp044_evBoxOk 4
      ⟨6721, 6737, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_68 :
    pcp044_evBoxOk 4
      ⟨6737, 6753, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_69 :
    pcp044_evBoxOk 4
      ⟨6753, 6761, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_70 :
    pcp044_evBoxOk 4
      ⟨6761, 6769, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_71 :
    pcp044_evBoxOk 4
      ⟨6769, 6777, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_72 :
    pcp044_evBoxOk 4
      ⟨6777, 6785, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_73 :
    pcp044_evBoxOk 4
      ⟨6785, 6793, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_74 :
    pcp044_evBoxOk 4
      ⟨6793, 6801, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_75 :
    pcp044_evBoxOk 4
      ⟨6801, 6809, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_76 :
    pcp044_evBoxOk 4
      ⟨6809, 6817, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_77 :
    pcp044_evBoxOk 4
      ⟨6817, 6825, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_78 :
    pcp044_evBoxOk 4
      ⟨6825, 6833, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_79 :
    pcp044_evBoxOk 4
      ⟨6833, 6841, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_80 :
    pcp044_evBoxOk 4
      ⟨6841, 6849, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_81 :
    pcp044_evBoxOk 4
      ⟨6849, 6857, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_82 :
    pcp044_evBoxOk 4
      ⟨6857, 6865, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_83 :
    pcp044_evBoxOk 4
      ⟨6865, 6873, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_84 :
    pcp044_evBoxOk 4
      ⟨6873, 6881, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_85 :
    pcp044_evBoxOk 4
      ⟨6881, 6889, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_86 :
    pcp044_evBoxOk 4
      ⟨6889, 6897, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_87 :
    pcp044_evBoxOk 4
      ⟨6897, 6905, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_88 :
    pcp044_evBoxOk 4
      ⟨6905, 6913, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_89 :
    pcp044_evBoxOk 4
      ⟨6913, 6921, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_90 :
    pcp044_evBoxOk 4
      ⟨6921, 6929, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_91 :
    pcp044_evBoxOk 4
      ⟨6929, 6937, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_92 :
    pcp044_evBoxOk 4
      ⟨6937, 6945, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_93 :
    pcp044_evBoxOk 4
      ⟨6945, 6953, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_94 :
    pcp044_evBoxOk 4
      ⟨6953, 6961, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_95 :
    pcp044_evBoxOk 4
      ⟨6961, 6969, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_96 :
    pcp044_evBoxOk 4
      ⟨6969, 6977, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_97 :
    pcp044_evBoxOk 4
      ⟨6977, 6985, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_98 :
    pcp044_evBoxOk 4
      ⟨6985, 6993, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_99 :
    pcp044_evBoxOk 4
      ⟨6993, 7001, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_100 :
    pcp044_evBoxOk 4
      ⟨7001, 7009, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_101 :
    pcp044_evBoxOk 4
      ⟨7009, 7017, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_102 :
    pcp044_evBoxOk 4
      ⟨7017, 7025, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_103 :
    pcp044_evBoxOk 4
      ⟨7025, 7033, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_104 :
    pcp044_evBoxOk 4
      ⟨7033, 7041, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_105 :
    pcp044_evBoxOk 4
      ⟨7041, 7049, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_106 :
    pcp044_evBoxOk 4
      ⟨7049, 7057, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_107 :
    pcp044_evBoxOk 4
      ⟨7057, 7065, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_108 :
    pcp044_evBoxOk 4
      ⟨7065, 7073, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_109 :
    pcp044_evBoxOk 4
      ⟨7073, 7081, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_110 :
    pcp044_evBoxOk 4
      ⟨7081, 7089, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_111 :
    pcp044_evBoxOk 4
      ⟨7089, 7097, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_112 :
    pcp044_evBoxOk 4
      ⟨7097, 7105, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_113 :
    pcp044_evBoxOk 4
      ⟨7105, 7113, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_114 :
    pcp044_evBoxOk 4
      ⟨7113, 7121, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_115 :
    pcp044_evBoxOk 4
      ⟨7121, 7129, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_116 :
    pcp044_evBoxOk 4
      ⟨7129, 7137, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_117 :
    pcp044_evBoxOk 4
      ⟨7137, 7145, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_118 :
    pcp044_evBoxOk 4
      ⟨7145, 7153, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_119 :
    pcp044_evBoxOk 4
      ⟨7153, 7161, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_120 :
    pcp044_evBoxOk 4
      ⟨7161, 7169, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_121 :
    pcp044_evBoxOk 4
      ⟨7169, 7177, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_122 :
    pcp044_evBoxOk 4
      ⟨7177, 7185, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_123 :
    pcp044_evBoxOk 4
      ⟨7185, 7193, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_124 :
    pcp044_evBoxOk 4
      ⟨7193, 7201, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_125 :
    pcp044_evBoxOk 4
      ⟨7201, 7209, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_126 :
    pcp044_evBoxOk 4
      ⟨7209, 7217, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_127 :
    pcp044_evBoxOk 4
      ⟨7217, 7225, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_128 :
    pcp044_evBoxOk 4
      ⟨7225, 7233, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_129 :
    pcp044_evBoxOk 4
      ⟨7233, 7241, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_130 :
    pcp044_evBoxOk 4
      ⟨7241, 7249, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_131 :
    pcp044_evBoxOk 4
      ⟨7249, 7257, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_132 :
    pcp044_evBoxOk 4
      ⟨7257, 7273, 1024, 21, 10, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_133 :
    pcp044_evBoxOk 4
      ⟨7273, 7289, 1024, 21, 9, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_134 :
    pcp044_evBoxOk 4
      ⟨7289, 7297, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_135 :
    pcp044_evBoxOk 4
      ⟨7297, 7305, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_136 :
    pcp044_evBoxOk 4
      ⟨7305, 7313, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_137 :
    pcp044_evBoxOk 4
      ⟨7313, 7321, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_138 :
    pcp044_evBoxOk 4
      ⟨7321, 7329, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_139 :
    pcp044_evBoxOk 4
      ⟨7329, 7337, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_140 :
    pcp044_evBoxOk 4
      ⟨7337, 7345, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_141 :
    pcp044_evBoxOk 4
      ⟨7345, 7353, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_142 :
    pcp044_evBoxOk 4
      ⟨7353, 7361, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_143 :
    pcp044_evBoxOk 4
      ⟨7361, 7369, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_144 :
    pcp044_evBoxOk 4
      ⟨7369, 7377, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_145 :
    pcp044_evBoxOk 4
      ⟨7377, 7385, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_146 :
    pcp044_evBoxOk 4
      ⟨7385, 7393, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_147 :
    pcp044_evBoxOk 4
      ⟨7393, 7401, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_148 :
    pcp044_evBoxOk 4
      ⟨7401, 7409, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_149 :
    pcp044_evBoxOk 4
      ⟨7409, 7417, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_150 :
    pcp044_evBoxOk 4
      ⟨7417, 7425, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_151 :
    pcp044_evBoxOk 4
      ⟨7425, 7433, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_152 :
    pcp044_evBoxOk 4
      ⟨7433, 7441, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_153 :
    pcp044_evBoxOk 4
      ⟨7441, 7449, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_154 :
    pcp044_evBoxOk 4
      ⟨7449, 7457, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_155 :
    pcp044_evBoxOk 4
      ⟨7457, 7465, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_156 :
    pcp044_evBoxOk 4
      ⟨7465, 7473, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_157 :
    pcp044_evBoxOk 4
      ⟨7473, 7481, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_158 :
    pcp044_evBoxOk 4
      ⟨7481, 7489, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_159 :
    pcp044_evBoxOk 4
      ⟨7489, 7497, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_160 :
    pcp044_evBoxOk 4
      ⟨7497, 7505, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_161 :
    pcp044_evBoxOk 4
      ⟨7505, 7513, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_162 :
    pcp044_evBoxOk 4
      ⟨7513, 7521, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_163 :
    pcp044_evBoxOk 4
      ⟨7521, 7529, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_164 :
    pcp044_evBoxOk 4
      ⟨7529, 7537, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_165 :
    pcp044_evBoxOk 4
      ⟨7537, 7545, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_166 :
    pcp044_evBoxOk 4
      ⟨7545, 7553, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_167 :
    pcp044_evBoxOk 4
      ⟨7553, 7561, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_168 :
    pcp044_evBoxOk 4
      ⟨7561, 7569, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_169 :
    pcp044_evBoxOk 4
      ⟨7569, 7577, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_170 :
    pcp044_evBoxOk 4
      ⟨7577, 7585, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_171 :
    pcp044_evBoxOk 4
      ⟨7585, 7593, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_172 :
    pcp044_evBoxOk 4
      ⟨7593, 7601, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_173 :
    pcp044_evBoxOk 4
      ⟨7601, 7609, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_174 :
    pcp044_evBoxOk 4
      ⟨7609, 7617, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_175 :
    pcp044_evBoxOk 4
      ⟨7617, 7625, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_176 :
    pcp044_evBoxOk 4
      ⟨7625, 7633, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_177 :
    pcp044_evBoxOk 4
      ⟨7633, 7641, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_178 :
    pcp044_evBoxOk 4
      ⟨7641, 7649, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_179 :
    pcp044_evBoxOk 4
      ⟨7649, 7657, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_180 :
    pcp044_evBoxOk 4
      ⟨7657, 7665, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_181 :
    pcp044_evBoxOk 4
      ⟨7665, 7673, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_182 :
    pcp044_evBoxOk 4
      ⟨7673, 7689, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_183 :
    pcp044_evBoxOk 4
      ⟨7689, 7705, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_184 :
    pcp044_evBoxOk 4
      ⟨7705, 7721, 1024, 21, 8, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_185 :
    pcp044_evBoxOk 4
      ⟨7721, 7737, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_186 :
    pcp044_evBoxOk 4
      ⟨7737, 7753, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_187 :
    pcp044_evBoxOk 4
      ⟨7753, 7769, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_188 :
    pcp044_evBoxOk 4
      ⟨7769, 7785, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_189 :
    pcp044_evBoxOk 4
      ⟨7785, 7801, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_190 :
    pcp044_evBoxOk 4
      ⟨7801, 7817, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_191 :
    pcp044_evBoxOk 4
      ⟨7817, 7833, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_192 :
    pcp044_evBoxOk 4
      ⟨7833, 7849, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_193 :
    pcp044_evBoxOk 4
      ⟨7849, 7865, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_194 :
    pcp044_evBoxOk 4
      ⟨7865, 7881, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_195 :
    pcp044_evBoxOk 4
      ⟨7881, 7897, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_196 :
    pcp044_evBoxOk 4
      ⟨7897, 7913, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_197 :
    pcp044_evBoxOk 4
      ⟨7913, 7929, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_198 :
    pcp044_evBoxOk 4
      ⟨7929, 7945, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_199 :
    pcp044_evBoxOk 4
      ⟨7945, 7961, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_200 :
    pcp044_evBoxOk 4
      ⟨7961, 7977, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_201 :
    pcp044_evBoxOk 4
      ⟨7977, 7993, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_202 :
    pcp044_evBoxOk 4
      ⟨7993, 8009, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_203 :
    pcp044_evBoxOk 4
      ⟨8009, 8025, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_204 :
    pcp044_evBoxOk 4
      ⟨8025, 8041, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_205 :
    pcp044_evBoxOk 4
      ⟨8041, 8057, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_206 :
    pcp044_evBoxOk 4
      ⟨8057, 8073, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_207 :
    pcp044_evBoxOk 4
      ⟨8073, 8089, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_208 :
    pcp044_evBoxOk 4
      ⟨8089, 8105, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_209 :
    pcp044_evBoxOk 4
      ⟨8105, 8121, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_210 :
    pcp044_evBoxOk 4
      ⟨8121, 8137, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_211 :
    pcp044_evBoxOk 4
      ⟨8137, 8153, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_212 :
    pcp044_evBoxOk 4
      ⟨8153, 8169, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_213 :
    pcp044_evBoxOk 4
      ⟨8169, 8185, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_214 :
    pcp044_evBoxOk 4
      ⟨8185, 8201, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_215 :
    pcp044_evBoxOk 4
      ⟨8201, 8217, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_216 :
    pcp044_evBoxOk 4
      ⟨8217, 8233, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_217 :
    pcp044_evBoxOk 4
      ⟨8233, 8249, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_218 :
    pcp044_evBoxOk 4
      ⟨8249, 8265, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_219 :
    pcp044_evBoxOk 4
      ⟨8265, 8281, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_220 :
    pcp044_evBoxOk 4
      ⟨8281, 8297, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_221 :
    pcp044_evBoxOk 4
      ⟨8297, 8313, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_222 :
    pcp044_evBoxOk 4
      ⟨8313, 8329, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_223 :
    pcp044_evBoxOk 4
      ⟨8329, 8345, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_224 :
    pcp044_evBoxOk 4
      ⟨8345, 8361, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_225 :
    pcp044_evBoxOk 4
      ⟨8361, 8377, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_226 :
    pcp044_evBoxOk 4
      ⟨8377, 8393, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_227 :
    pcp044_evBoxOk 4
      ⟨8393, 8409, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_228 :
    pcp044_evBoxOk 4
      ⟨8409, 8425, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_229 :
    pcp044_evBoxOk 4
      ⟨8425, 8441, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_230 :
    pcp044_evBoxOk 4
      ⟨8441, 8457, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_231 :
    pcp044_evBoxOk 4
      ⟨8457, 8473, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_232 :
    pcp044_evBoxOk 4
      ⟨8473, 8489, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_233 :
    pcp044_evBoxOk 4
      ⟨8489, 8505, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_234 :
    pcp044_evBoxOk 4
      ⟨8505, 8521, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_235 :
    pcp044_evBoxOk 4
      ⟨8521, 8537, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_236 :
    pcp044_evBoxOk 4
      ⟨8537, 8553, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_237 :
    pcp044_evBoxOk 4
      ⟨8553, 8569, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_238 :
    pcp044_evBoxOk 4
      ⟨8569, 8585, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_239 :
    pcp044_evBoxOk 4
      ⟨8585, 8601, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_240 :
    pcp044_evBoxOk 4
      ⟨8601, 8617, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_241 :
    pcp044_evBoxOk 4
      ⟨8617, 8633, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_242 :
    pcp044_evBoxOk 4
      ⟨8633, 8649, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_243 :
    pcp044_evBoxOk 4
      ⟨8649, 8665, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_244 :
    pcp044_evBoxOk 4
      ⟨8665, 8681, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_245 :
    pcp044_evBoxOk 4
      ⟨8681, 8697, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_246 :
    pcp044_evBoxOk 4
      ⟨8697, 8713, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_247 :
    pcp044_evBoxOk 4
      ⟨8713, 8729, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_248 :
    pcp044_evBoxOk 4
      ⟨8729, 8745, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_249 :
    pcp044_evBoxOk 4
      ⟨8745, 8761, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_250 :
    pcp044_evBoxOk 4
      ⟨8761, 8777, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_251 :
    pcp044_evBoxOk 4
      ⟨8777, 8793, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_252 :
    pcp044_evBoxOk 4
      ⟨8793, 8809, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_253 :
    pcp044_evBoxOk 4
      ⟨8809, 8825, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_254 :
    pcp044_evBoxOk 4
      ⟨8825, 8841, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_255 :
    pcp044_evBoxOk 4
      ⟨8841, 8857, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_256 :
    pcp044_evBoxOk 4
      ⟨8857, 8873, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_257 :
    pcp044_evBoxOk 4
      ⟨8873, 8889, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_258 :
    pcp044_evBoxOk 4
      ⟨8889, 8905, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_259 :
    pcp044_evBoxOk 4
      ⟨8905, 8921, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_260 :
    pcp044_evBoxOk 4
      ⟨8921, 8937, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_261 :
    pcp044_evBoxOk 4
      ⟨8937, 8953, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_262 :
    pcp044_evBoxOk 4
      ⟨8953, 8969, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_263 :
    pcp044_evBoxOk 4
      ⟨8969, 8985, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_264 :
    pcp044_evBoxOk 4
      ⟨8985, 9001, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_265 :
    pcp044_evBoxOk 4
      ⟨9001, 9017, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_266 :
    pcp044_evBoxOk 4
      ⟨9017, 9033, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_267 :
    pcp044_evBoxOk 4
      ⟨9033, 9049, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_268 :
    pcp044_evBoxOk 4
      ⟨9049, 9065, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_269 :
    pcp044_evBoxOk 4
      ⟨9065, 9081, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_270 :
    pcp044_evBoxOk 4
      ⟨9081, 9097, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_271 :
    pcp044_evBoxOk 4
      ⟨9097, 9113, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_272 :
    pcp044_evBoxOk 4
      ⟨9113, 9129, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_273 :
    pcp044_evBoxOk 4
      ⟨9129, 9145, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_274 :
    pcp044_evBoxOk 4
      ⟨9145, 9161, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_275 :
    pcp044_evBoxOk 4
      ⟨9161, 9177, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_276 :
    pcp044_evBoxOk 4
      ⟨9177, 9193, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_277 :
    pcp044_evBoxOk 4
      ⟨9193, 9209, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_278 :
    pcp044_evBoxOk 4
      ⟨9209, 9225, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_279 :
    pcp044_evBoxOk 4
      ⟨9225, 9241, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_280 :
    pcp044_evBoxOk 4
      ⟨9241, 9257, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_281 :
    pcp044_evBoxOk 4
      ⟨9257, 9273, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_282 :
    pcp044_evBoxOk 4
      ⟨9273, 9289, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_283 :
    pcp044_evBoxOk 4
      ⟨9289, 9305, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_284 :
    pcp044_evBoxOk 4
      ⟨9305, 9321, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_285 :
    pcp044_evBoxOk 4
      ⟨9321, 9337, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_286 :
    pcp044_evBoxOk 4
      ⟨9337, 9353, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_287 :
    pcp044_evBoxOk 4
      ⟨9353, 9369, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_288 :
    pcp044_evBoxOk 4
      ⟨9369, 9385, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_289 :
    pcp044_evBoxOk 4
      ⟨9385, 9401, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_290 :
    pcp044_evBoxOk 4
      ⟨9401, 9417, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_291 :
    pcp044_evBoxOk 4
      ⟨9417, 9433, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_292 :
    pcp044_evBoxOk 4
      ⟨9433, 9449, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_293 :
    pcp044_evBoxOk 4
      ⟨9449, 9465, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_294 :
    pcp044_evBoxOk 4
      ⟨9465, 9481, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_295 :
    pcp044_evBoxOk 4
      ⟨9481, 9497, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_296 :
    pcp044_evBoxOk 4
      ⟨9497, 9513, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_297 :
    pcp044_evBoxOk 4
      ⟨9513, 9529, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_298 :
    pcp044_evBoxOk 4
      ⟨9529, 9545, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_299 :
    pcp044_evBoxOk 4
      ⟨9545, 9561, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_300 :
    pcp044_evBoxOk 4
      ⟨9561, 9577, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_301 :
    pcp044_evBoxOk 4
      ⟨9577, 9593, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_302 :
    pcp044_evBoxOk 4
      ⟨9593, 9609, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_303 :
    pcp044_evBoxOk 4
      ⟨9609, 9625, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_304 :
    pcp044_evBoxOk 4
      ⟨9625, 9641, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_305 :
    pcp044_evBoxOk 4
      ⟨9641, 9657, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_306 :
    pcp044_evBoxOk 4
      ⟨9657, 9673, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_307 :
    pcp044_evBoxOk 4
      ⟨9673, 9689, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_308 :
    pcp044_evBoxOk 4
      ⟨9689, 9705, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_309 :
    pcp044_evBoxOk 4
      ⟨9705, 9721, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_310 :
    pcp044_evBoxOk 4
      ⟨9721, 9737, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_311 :
    pcp044_evBoxOk 4
      ⟨9737, 9753, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_312 :
    pcp044_evBoxOk 4
      ⟨9753, 9769, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_313 :
    pcp044_evBoxOk 4
      ⟨9769, 9785, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_314 :
    pcp044_evBoxOk 4
      ⟨9785, 9801, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_315 :
    pcp044_evBoxOk 4
      ⟨9801, 9817, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_316 :
    pcp044_evBoxOk 4
      ⟨9817, 9833, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_317 :
    pcp044_evBoxOk 4
      ⟨9833, 9849, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_318 :
    pcp044_evBoxOk 4
      ⟨9849, 9865, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_319 :
    pcp044_evBoxOk 4
      ⟨9865, 9881, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_320 :
    pcp044_evBoxOk 4
      ⟨9881, 9897, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_321 :
    pcp044_evBoxOk 4
      ⟨9897, 9913, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_322 :
    pcp044_evBoxOk 4
      ⟨9913, 9929, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_323 :
    pcp044_evBoxOk 4
      ⟨9929, 9945, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_324 :
    pcp044_evBoxOk 4
      ⟨9945, 9961, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_325 :
    pcp044_evBoxOk 4
      ⟨9961, 9977, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_326 :
    pcp044_evBoxOk 4
      ⟨9977, 9993, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_327 :
    pcp044_evBoxOk 4
      ⟨9993, 10009, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_328 :
    pcp044_evBoxOk 4
      ⟨10009, 10025, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_329 :
    pcp044_evBoxOk 4
      ⟨10025, 10041, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_330 :
    pcp044_evBoxOk 4
      ⟨10041, 10057, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_331 :
    pcp044_evBoxOk 4
      ⟨10057, 10073, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_332 :
    pcp044_evBoxOk 4
      ⟨10073, 10089, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_333 :
    pcp044_evBoxOk 4
      ⟨10089, 10105, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_334 :
    pcp044_evBoxOk 4
      ⟨10105, 10121, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_335 :
    pcp044_evBoxOk 4
      ⟨10121, 10137, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_336 :
    pcp044_evBoxOk 4
      ⟨10137, 10153, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_337 :
    pcp044_evBoxOk 4
      ⟨10153, 10169, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_338 :
    pcp044_evBoxOk 4
      ⟨10169, 10185, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_339 :
    pcp044_evBoxOk 4
      ⟨10185, 10201, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_340 :
    pcp044_evBoxOk 4
      ⟨10201, 10217, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_341 :
    pcp044_evBoxOk 4
      ⟨10217, 10233, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_342 :
    pcp044_evBoxOk 4
      ⟨10233, 10249, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_343 :
    pcp044_evBoxOk 4
      ⟨10249, 10265, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_344 :
    pcp044_evBoxOk 4
      ⟨10265, 10281, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_345 :
    pcp044_evBoxOk 4
      ⟨10281, 10297, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_346 :
    pcp044_evBoxOk 4
      ⟨10297, 10313, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_347 :
    pcp044_evBoxOk 4
      ⟨10313, 10329, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_348 :
    pcp044_evBoxOk 4
      ⟨10329, 10361, 1024, 19, 7, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_349 :
    pcp044_evBoxOk 4
      ⟨10361, 10393, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_350 :
    pcp044_evBoxOk 4
      ⟨10393, 10425, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_351 :
    pcp044_evBoxOk 4
      ⟨10425, 10457, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_352 :
    pcp044_evBoxOk 4
      ⟨10457, 10489, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_353 :
    pcp044_evBoxOk 4
      ⟨10489, 10521, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_354 :
    pcp044_evBoxOk 4
      ⟨10521, 10553, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_355 :
    pcp044_evBoxOk 4
      ⟨10553, 10585, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_356 :
    pcp044_evBoxOk 4
      ⟨10585, 10617, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_357 :
    pcp044_evBoxOk 4
      ⟨10617, 10649, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_358 :
    pcp044_evBoxOk 4
      ⟨10649, 10681, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_359 :
    pcp044_evBoxOk 4
      ⟨10681, 10713, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_360 :
    pcp044_evBoxOk 4
      ⟨10713, 10745, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_361 :
    pcp044_evBoxOk 4
      ⟨10745, 10777, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_362 :
    pcp044_evBoxOk 4
      ⟨10777, 10809, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_363 :
    pcp044_evBoxOk 4
      ⟨10809, 10841, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_364 :
    pcp044_evBoxOk 4
      ⟨10841, 10873, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_365 :
    pcp044_evBoxOk 4
      ⟨10873, 10905, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_366 :
    pcp044_evBoxOk 4
      ⟨10905, 10937, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_367 :
    pcp044_evBoxOk 4
      ⟨10937, 10969, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_368 :
    pcp044_evBoxOk 4
      ⟨10969, 11001, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_369 :
    pcp044_evBoxOk 4
      ⟨11001, 11033, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_370 :
    pcp044_evBoxOk 4
      ⟨11033, 11065, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_371 :
    pcp044_evBoxOk 4
      ⟨11065, 11097, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_372 :
    pcp044_evBoxOk 4
      ⟨11097, 11129, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_373 :
    pcp044_evBoxOk 4
      ⟨11129, 11161, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_374 :
    pcp044_evBoxOk 4
      ⟨11161, 11193, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_375 :
    pcp044_evBoxOk 4
      ⟨11193, 11225, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_376 :
    pcp044_evBoxOk 4
      ⟨11225, 11289, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_377 :
    pcp044_evBoxOk 4
      ⟨11289, 11353, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_378 :
    pcp044_evBoxOk 4
      ⟨11353, 11417, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_379 :
    pcp044_evBoxOk 4
      ⟨11417, 11481, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_380 :
    pcp044_evBoxOk 4
      ⟨11481, 11545, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_381 :
    pcp044_evBoxOk 4
      ⟨11545, 11609, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_382 :
    pcp044_evBoxOk 4
      ⟨11609, 11673, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_383 :
    pcp044_evBoxOk 4
      ⟨11673, 11737, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_384 :
    pcp044_evBoxOk 4
      ⟨11737, 11801, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_385 :
    pcp044_evBoxOk 4
      ⟨11801, 11865, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_386 :
    pcp044_evBoxOk 4
      ⟨11865, 11929, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_387 :
    pcp044_evBoxOk 4
      ⟨11929, 11993, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_388 :
    pcp044_evBoxOk 4
      ⟨11993, 12057, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_389 :
    pcp044_evBoxOk 4
      ⟨12057, 12121, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_390 :
    pcp044_evBoxOk 4
      ⟨12121, 12185, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_391 :
    pcp044_evBoxOk 4
      ⟨12185, 12249, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_392 :
    pcp044_evBoxOk 4
      ⟨12249, 12313, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_393 :
    pcp044_evBoxOk 4
      ⟨12313, 12377, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_394 :
    pcp044_evBoxOk 4
      ⟨12377, 12441, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_395 :
    pcp044_evBoxOk 4
      ⟨12441, 12505, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_396 :
    pcp044_evBoxOk 4
      ⟨12505, 12569, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_397 :
    pcp044_evBoxOk 4
      ⟨12569, 12633, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_398 :
    pcp044_evBoxOk 4
      ⟨12633, 12697, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_399 :
    pcp044_evBoxOk 4
      ⟨12697, 12825, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_400 :
    pcp044_evBoxOk 4
      ⟨12825, 12953, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_401 :
    pcp044_evBoxOk 4
      ⟨12953, 13081, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_402 :
    pcp044_evBoxOk 4
      ⟨13081, 13209, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_403 :
    pcp044_evBoxOk 4
      ⟨13209, 13337, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_404 :
    pcp044_evBoxOk 4
      ⟨13337, 13465, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_405 :
    pcp044_evBoxOk 4
      ⟨13465, 13593, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_406 :
    pcp044_evBoxOk 4
      ⟨13593, 13721, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_407 :
    pcp044_evBoxOk 4
      ⟨13721, 13849, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_408 :
    pcp044_evBoxOk 4
      ⟨13849, 13977, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_409 :
    pcp044_evBoxOk 4
      ⟨13977, 14105, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_410 :
    pcp044_evBoxOk 4
      ⟨14105, 14233, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_411 :
    pcp044_evBoxOk 4
      ⟨14233, 14361, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_412 :
    pcp044_evBoxOk 4
      ⟨14361, 14489, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_413 :
    pcp044_evBoxOk 4
      ⟨14489, 14617, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_414 :
    pcp044_evBoxOk 4
      ⟨14617, 14745, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_415 :
    pcp044_evBoxOk 4
      ⟨14745, 14873, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_416 :
    pcp044_evBoxOk 4
      ⟨14873, 15001, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_417 :
    pcp044_evBoxOk 4
      ⟨15001, 15129, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_418 :
    pcp044_evBoxOk 4
      ⟨15129, 15257, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_419 :
    pcp044_evBoxOk 4
      ⟨15257, 15385, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_420 :
    pcp044_evBoxOk 4
      ⟨15385, 15641, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_421 :
    pcp044_evBoxOk 4
      ⟨15641, 15897, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_422 :
    pcp044_evBoxOk 4
      ⟨15897, 16153, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_423 :
    pcp044_evBoxOk 4
      ⟨16153, 16409, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_424 :
    pcp044_evBoxOk 4
      ⟨16409, 16665, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_425 :
    pcp044_evBoxOk 4
      ⟨16665, 16921, 1024, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_426 :
    pcp044_evBoxOk 4
      ⟨16921, 17177, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_427 :
    pcp044_evBoxOk 4
      ⟨17177, 17433, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_428 :
    pcp044_evBoxOk 4
      ⟨17433, 17689, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_429 :
    pcp044_evBoxOk 4
      ⟨17689, 17945, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_430 :
    pcp044_evBoxOk 4
      ⟨17945, 18201, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_431 :
    pcp044_evBoxOk 4
      ⟨18201, 18457, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_432 :
    pcp044_evBoxOk 4
      ⟨18457, 18713, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_433 :
    pcp044_evBoxOk 4
      ⟨18713, 18969, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_434 :
    pcp044_evBoxOk 4
      ⟨18969, 19225, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_435 :
    pcp044_evBoxOk 4
      ⟨19225, 19481, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_436 :
    pcp044_evBoxOk 4
      ⟨19481, 19737, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_437 :
    pcp044_evBoxOk 4
      ⟨19737, 19993, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_438 :
    pcp044_evBoxOk 4
      ⟨19993, 20249, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_439 :
    pcp044_evBoxOk 4
      ⟨20249, 20505, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_440 :
    pcp044_evBoxOk 4
      ⟨20505, 20761, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_441 :
    pcp044_evBoxOk 4
      ⟨20761, 21273, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_442 :
    pcp044_evBoxOk 4
      ⟨21273, 21785, 1024, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_443 :
    pcp044_evBoxOk 4
      ⟨21785, 22297, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_444 :
    pcp044_evBoxOk 4
      ⟨22297, 22809, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_445 :
    pcp044_evBoxOk 4
      ⟨22809, 23321, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_446 :
    pcp044_evBoxOk 4
      ⟨23321, 23833, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_447 :
    pcp044_evBoxOk 4
      ⟨23833, 24345, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_448 :
    pcp044_evBoxOk 4
      ⟨24345, 24857, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_449 :
    pcp044_evBoxOk 4
      ⟨24857, 25369, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_450 :
    pcp044_evBoxOk 4
      ⟨25369, 25881, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_451 :
    pcp044_evBoxOk 4
      ⟨25881, 26393, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_452 :
    pcp044_evBoxOk 4
      ⟨26393, 26905, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_453 :
    pcp044_evBoxOk 4
      ⟨26905, 27417, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_454 :
    pcp044_evBoxOk 4
      ⟨27417, 27929, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_455 :
    pcp044_evBoxOk 4
      ⟨27929, 28441, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_456 :
    pcp044_evBoxOk 4
      ⟨28441, 28953, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_457 :
    pcp044_evBoxOk 4
      ⟨28953, 29465, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_458 :
    pcp044_evBoxOk 4
      ⟨29465, 29977, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_459 :
    pcp044_evBoxOk 4
      ⟨29977, 30489, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_460 :
    pcp044_evBoxOk 4
      ⟨30489, 31001, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_461 :
    pcp044_evBoxOk 4
      ⟨31001, 31513, 1024, 9, 2, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_462 :
    pcp044_evBoxOk 4
      ⟨31513, 32537, 1024, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_463 :
    pcp044_evBoxOk 4
      ⟨32537, 33561, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_464 :
    pcp044_evBoxOk 4
      ⟨33561, 34585, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_465 :
    pcp044_evBoxOk 4
      ⟨34585, 35609, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_466 :
    pcp044_evBoxOk 4
      ⟨35609, 36633, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_467 :
    pcp044_evBoxOk 4
      ⟨36633, 37657, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_468 :
    pcp044_evBoxOk 4
      ⟨37657, 38681, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_469 :
    pcp044_evBoxOk 4
      ⟨38681, 39705, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_470 :
    pcp044_evBoxOk 4
      ⟨39705, 40729, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_471 :
    pcp044_evBoxOk 4
      ⟨40729, 41753, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_472 :
    pcp044_evBoxOk 4
      ⟨41753, 42777, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_473 :
    pcp044_evBoxOk 4
      ⟨42777, 43801, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_474 :
    pcp044_evBoxOk 4
      ⟨43801, 44825, 1024, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_475 :
    pcp044_evBoxOk 4
      ⟨44825, 45849, 1024, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_476 :
    pcp044_evBoxOk 4
      ⟨45849, 46873, 1024, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_477 :
    pcp044_evBoxOk 4
      ⟨46873, 47897, 1024, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp044_ev4_s1_478 :
    pcp044_evBoxOk 4
      ⟨47897, 49152, 1024, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp044_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5451, 5453, 1024, 26, 7, 1⟩, ⟨5453, 5457, 1024, 26, 7, 2⟩, ⟨5457, 5465, 1024, 22, 7, 2⟩,
   ⟨5465, 5473, 1024, 22, 7, 2⟩, ⟨5473, 5481, 1024, 22, 7, 1⟩, ⟨5481, 5489, 1024, 22, 7, 1⟩,
   ⟨5489, 5505, 1024, 22, 7, 2⟩, ⟨5505, 5521, 1024, 22, 7, 2⟩, ⟨5521, 5537, 1024, 22, 7, 1⟩,
   ⟨5537, 5553, 1024, 22, 6, 1⟩, ⟨5553, 5569, 1024, 22, 6, 1⟩, ⟨5569, 5585, 1024, 22, 6, 1⟩,
   ⟨5585, 5601, 1024, 22, 6, 1⟩, ⟨5601, 5617, 1024, 22, 6, 1⟩, ⟨5617, 5633, 1024, 22, 6, 1⟩,
   ⟨5633, 5649, 1024, 22, 6, 1⟩, ⟨5649, 5665, 1024, 22, 6, 1⟩, ⟨5665, 5697, 1024, 22, 7, 2⟩,
   ⟨5697, 5729, 1024, 22, 7, 1⟩, ⟨5729, 5761, 1024, 22, 6, 1⟩, ⟨5761, 5793, 1024, 22, 6, 1⟩,
   ⟨5793, 5825, 1024, 22, 6, 1⟩, ⟨5825, 5857, 1024, 22, 6, 1⟩, ⟨5857, 5889, 1024, 22, 6, 1⟩,
   ⟨5889, 5921, 1024, 22, 6, 1⟩, ⟨5921, 5953, 1024, 22, 6, 1⟩, ⟨5953, 5985, 1024, 22, 6, 1⟩,
   ⟨5985, 6017, 1024, 22, 6, 1⟩, ⟨6017, 6049, 1024, 22, 6, 1⟩, ⟨6049, 6081, 1024, 22, 7, 1⟩,
   ⟨6081, 6113, 1024, 22, 6, 2⟩, ⟨6113, 6145, 1024, 22, 7, 2⟩, ⟨6145, 6177, 1024, 21, 8, 2⟩,
   ⟨6177, 6193, 1024, 21, 6, 1⟩, ⟨6193, 6209, 1024, 21, 6, 1⟩, ⟨6209, 6225, 1024, 21, 6, 1⟩,
   ⟨6225, 6241, 1024, 21, 6, 1⟩, ⟨6241, 6257, 1024, 21, 6, 1⟩, ⟨6257, 6273, 1024, 21, 6, 1⟩,
   ⟨6273, 6289, 1024, 21, 6, 1⟩, ⟨6289, 6305, 1024, 21, 6, 1⟩, ⟨6305, 6321, 1024, 21, 6, 1⟩,
   ⟨6321, 6337, 1024, 21, 6, 1⟩, ⟨6337, 6353, 1024, 21, 6, 1⟩, ⟨6353, 6369, 1024, 21, 6, 1⟩,
   ⟨6369, 6385, 1024, 21, 6, 1⟩, ⟨6385, 6401, 1024, 21, 6, 1⟩, ⟨6401, 6417, 1024, 21, 6, 1⟩,
   ⟨6417, 6433, 1024, 21, 6, 1⟩, ⟨6433, 6449, 1024, 21, 6, 1⟩, ⟨6449, 6465, 1024, 21, 7, 1⟩,
   ⟨6465, 6481, 1024, 21, 7, 1⟩, ⟨6481, 6497, 1024, 21, 7, 1⟩, ⟨6497, 6513, 1024, 21, 7, 1⟩,
   ⟨6513, 6529, 1024, 21, 7, 1⟩, ⟨6529, 6545, 1024, 21, 7, 1⟩, ⟨6545, 6561, 1024, 21, 8, 1⟩,
   ⟨6561, 6577, 1024, 21, 7, 2⟩, ⟨6577, 6593, 1024, 21, 7, 2⟩, ⟨6593, 6609, 1024, 21, 7, 2⟩]
def pcp044_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨6609, 6625, 1024, 21, 7, 2⟩, ⟨6625, 6641, 1024, 21, 7, 2⟩, ⟨6641, 6657, 1024, 21, 7, 2⟩,
   ⟨6657, 6673, 1024, 21, 7, 2⟩, ⟨6673, 6689, 1024, 21, 7, 2⟩, ⟨6689, 6705, 1024, 21, 7, 2⟩,
   ⟨6705, 6721, 1024, 21, 7, 2⟩, ⟨6721, 6737, 1024, 21, 8, 2⟩, ⟨6737, 6753, 1024, 21, 8, 2⟩,
   ⟨6753, 6761, 1024, 21, 7, 1⟩, ⟨6761, 6769, 1024, 21, 7, 1⟩, ⟨6769, 6777, 1024, 21, 7, 1⟩,
   ⟨6777, 6785, 1024, 21, 7, 1⟩, ⟨6785, 6793, 1024, 21, 7, 1⟩, ⟨6793, 6801, 1024, 21, 7, 1⟩,
   ⟨6801, 6809, 1024, 21, 7, 1⟩, ⟨6809, 6817, 1024, 21, 7, 1⟩, ⟨6817, 6825, 1024, 21, 7, 1⟩,
   ⟨6825, 6833, 1024, 21, 7, 1⟩, ⟨6833, 6841, 1024, 21, 7, 1⟩, ⟨6841, 6849, 1024, 21, 7, 1⟩,
   ⟨6849, 6857, 1024, 21, 7, 1⟩, ⟨6857, 6865, 1024, 21, 7, 1⟩, ⟨6865, 6873, 1024, 21, 7, 1⟩,
   ⟨6873, 6881, 1024, 21, 7, 1⟩, ⟨6881, 6889, 1024, 21, 7, 1⟩, ⟨6889, 6897, 1024, 21, 7, 1⟩,
   ⟨6897, 6905, 1024, 21, 7, 1⟩, ⟨6905, 6913, 1024, 21, 7, 1⟩, ⟨6913, 6921, 1024, 21, 7, 1⟩,
   ⟨6921, 6929, 1024, 21, 7, 1⟩, ⟨6929, 6937, 1024, 21, 7, 1⟩, ⟨6937, 6945, 1024, 21, 7, 1⟩,
   ⟨6945, 6953, 1024, 21, 7, 1⟩, ⟨6953, 6961, 1024, 21, 7, 1⟩, ⟨6961, 6969, 1024, 21, 7, 1⟩,
   ⟨6969, 6977, 1024, 21, 7, 1⟩, ⟨6977, 6985, 1024, 21, 7, 1⟩, ⟨6985, 6993, 1024, 21, 7, 1⟩,
   ⟨6993, 7001, 1024, 21, 7, 1⟩, ⟨7001, 7009, 1024, 21, 7, 1⟩, ⟨7009, 7017, 1024, 21, 7, 1⟩,
   ⟨7017, 7025, 1024, 21, 7, 1⟩, ⟨7025, 7033, 1024, 21, 7, 1⟩, ⟨7033, 7041, 1024, 21, 7, 1⟩,
   ⟨7041, 7049, 1024, 21, 7, 1⟩, ⟨7049, 7057, 1024, 21, 7, 1⟩, ⟨7057, 7065, 1024, 21, 7, 1⟩,
   ⟨7065, 7073, 1024, 21, 7, 1⟩, ⟨7073, 7081, 1024, 21, 7, 1⟩, ⟨7081, 7089, 1024, 21, 7, 1⟩,
   ⟨7089, 7097, 1024, 21, 7, 1⟩, ⟨7097, 7105, 1024, 21, 7, 1⟩, ⟨7105, 7113, 1024, 21, 7, 1⟩,
   ⟨7113, 7121, 1024, 21, 7, 1⟩, ⟨7121, 7129, 1024, 21, 7, 1⟩, ⟨7129, 7137, 1024, 21, 7, 1⟩,
   ⟨7137, 7145, 1024, 21, 7, 1⟩, ⟨7145, 7153, 1024, 21, 7, 1⟩, ⟨7153, 7161, 1024, 21, 7, 1⟩]
def pcp044_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨7161, 7169, 1024, 21, 7, 1⟩, ⟨7169, 7177, 1024, 21, 7, 1⟩, ⟨7177, 7185, 1024, 21, 7, 1⟩,
   ⟨7185, 7193, 1024, 21, 7, 1⟩, ⟨7193, 7201, 1024, 21, 7, 1⟩, ⟨7201, 7209, 1024, 21, 7, 1⟩,
   ⟨7209, 7217, 1024, 21, 7, 1⟩, ⟨7217, 7225, 1024, 21, 7, 1⟩, ⟨7225, 7233, 1024, 21, 7, 1⟩,
   ⟨7233, 7241, 1024, 21, 7, 1⟩, ⟨7241, 7249, 1024, 21, 7, 1⟩, ⟨7249, 7257, 1024, 21, 7, 1⟩,
   ⟨7257, 7273, 1024, 21, 10, 2⟩, ⟨7273, 7289, 1024, 21, 9, 2⟩, ⟨7289, 7297, 1024, 21, 7, 1⟩,
   ⟨7297, 7305, 1024, 21, 7, 1⟩, ⟨7305, 7313, 1024, 21, 7, 1⟩, ⟨7313, 7321, 1024, 21, 7, 1⟩,
   ⟨7321, 7329, 1024, 21, 7, 1⟩, ⟨7329, 7337, 1024, 21, 7, 1⟩, ⟨7337, 7345, 1024, 21, 7, 1⟩,
   ⟨7345, 7353, 1024, 21, 7, 1⟩, ⟨7353, 7361, 1024, 21, 7, 1⟩, ⟨7361, 7369, 1024, 21, 7, 1⟩,
   ⟨7369, 7377, 1024, 21, 7, 1⟩, ⟨7377, 7385, 1024, 21, 7, 1⟩, ⟨7385, 7393, 1024, 21, 7, 1⟩,
   ⟨7393, 7401, 1024, 21, 7, 1⟩, ⟨7401, 7409, 1024, 21, 7, 1⟩, ⟨7409, 7417, 1024, 21, 7, 1⟩,
   ⟨7417, 7425, 1024, 21, 7, 1⟩, ⟨7425, 7433, 1024, 21, 7, 1⟩, ⟨7433, 7441, 1024, 21, 7, 1⟩,
   ⟨7441, 7449, 1024, 21, 7, 1⟩, ⟨7449, 7457, 1024, 21, 7, 1⟩, ⟨7457, 7465, 1024, 21, 7, 1⟩,
   ⟨7465, 7473, 1024, 21, 7, 1⟩, ⟨7473, 7481, 1024, 21, 7, 1⟩, ⟨7481, 7489, 1024, 21, 7, 1⟩,
   ⟨7489, 7497, 1024, 21, 7, 1⟩, ⟨7497, 7505, 1024, 21, 7, 1⟩, ⟨7505, 7513, 1024, 21, 7, 1⟩,
   ⟨7513, 7521, 1024, 21, 7, 1⟩, ⟨7521, 7529, 1024, 21, 7, 1⟩, ⟨7529, 7537, 1024, 21, 7, 1⟩,
   ⟨7537, 7545, 1024, 21, 7, 1⟩, ⟨7545, 7553, 1024, 21, 7, 1⟩, ⟨7553, 7561, 1024, 21, 7, 1⟩,
   ⟨7561, 7569, 1024, 21, 7, 1⟩, ⟨7569, 7577, 1024, 21, 7, 1⟩, ⟨7577, 7585, 1024, 21, 7, 1⟩,
   ⟨7585, 7593, 1024, 21, 7, 1⟩, ⟨7593, 7601, 1024, 21, 7, 1⟩, ⟨7601, 7609, 1024, 21, 7, 1⟩,
   ⟨7609, 7617, 1024, 21, 7, 1⟩, ⟨7617, 7625, 1024, 21, 7, 1⟩, ⟨7625, 7633, 1024, 21, 7, 1⟩,
   ⟨7633, 7641, 1024, 21, 7, 1⟩, ⟨7641, 7649, 1024, 21, 7, 1⟩, ⟨7649, 7657, 1024, 21, 7, 1⟩]
def pcp044_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨7657, 7665, 1024, 21, 7, 1⟩, ⟨7665, 7673, 1024, 21, 7, 1⟩, ⟨7673, 7689, 1024, 21, 8, 2⟩,
   ⟨7689, 7705, 1024, 21, 8, 2⟩, ⟨7705, 7721, 1024, 21, 8, 2⟩, ⟨7721, 7737, 1024, 21, 7, 2⟩,
   ⟨7737, 7753, 1024, 21, 7, 2⟩, ⟨7753, 7769, 1024, 21, 7, 2⟩, ⟨7769, 7785, 1024, 21, 7, 2⟩,
   ⟨7785, 7801, 1024, 21, 7, 2⟩, ⟨7801, 7817, 1024, 21, 7, 2⟩, ⟨7817, 7833, 1024, 21, 7, 2⟩,
   ⟨7833, 7849, 1024, 21, 7, 2⟩, ⟨7849, 7865, 1024, 21, 7, 2⟩, ⟨7865, 7881, 1024, 21, 7, 2⟩,
   ⟨7881, 7897, 1024, 21, 7, 2⟩, ⟨7897, 7913, 1024, 21, 7, 2⟩, ⟨7913, 7929, 1024, 21, 7, 2⟩,
   ⟨7929, 7945, 1024, 21, 7, 2⟩, ⟨7945, 7961, 1024, 21, 7, 2⟩, ⟨7961, 7977, 1024, 21, 7, 2⟩,
   ⟨7977, 7993, 1024, 21, 7, 2⟩, ⟨7993, 8009, 1024, 21, 7, 2⟩, ⟨8009, 8025, 1024, 21, 7, 2⟩,
   ⟨8025, 8041, 1024, 21, 6, 2⟩, ⟨8041, 8057, 1024, 21, 6, 2⟩, ⟨8057, 8073, 1024, 21, 6, 2⟩,
   ⟨8073, 8089, 1024, 21, 6, 2⟩, ⟨8089, 8105, 1024, 21, 6, 2⟩, ⟨8105, 8121, 1024, 21, 7, 1⟩,
   ⟨8121, 8137, 1024, 21, 7, 1⟩, ⟨8137, 8153, 1024, 21, 7, 1⟩, ⟨8153, 8169, 1024, 21, 7, 1⟩,
   ⟨8169, 8185, 1024, 21, 7, 1⟩, ⟨8185, 8201, 1024, 21, 7, 1⟩, ⟨8201, 8217, 1024, 20, 7, 1⟩,
   ⟨8217, 8233, 1024, 20, 7, 1⟩, ⟨8233, 8249, 1024, 20, 6, 1⟩, ⟨8249, 8265, 1024, 20, 6, 1⟩,
   ⟨8265, 8281, 1024, 20, 6, 1⟩, ⟨8281, 8297, 1024, 20, 6, 1⟩, ⟨8297, 8313, 1024, 20, 6, 1⟩,
   ⟨8313, 8329, 1024, 20, 6, 1⟩, ⟨8329, 8345, 1024, 20, 6, 1⟩, ⟨8345, 8361, 1024, 20, 6, 1⟩,
   ⟨8361, 8377, 1024, 20, 6, 1⟩, ⟨8377, 8393, 1024, 20, 6, 1⟩, ⟨8393, 8409, 1024, 20, 6, 1⟩,
   ⟨8409, 8425, 1024, 20, 6, 1⟩, ⟨8425, 8441, 1024, 20, 6, 1⟩, ⟨8441, 8457, 1024, 20, 6, 1⟩,
   ⟨8457, 8473, 1024, 20, 6, 1⟩, ⟨8473, 8489, 1024, 20, 6, 1⟩, ⟨8489, 8505, 1024, 20, 6, 1⟩,
   ⟨8505, 8521, 1024, 20, 6, 1⟩, ⟨8521, 8537, 1024, 20, 6, 1⟩, ⟨8537, 8553, 1024, 20, 6, 1⟩,
   ⟨8553, 8569, 1024, 20, 6, 1⟩, ⟨8569, 8585, 1024, 20, 6, 1⟩, ⟨8585, 8601, 1024, 20, 6, 1⟩]
def pcp044_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨8601, 8617, 1024, 20, 6, 1⟩, ⟨8617, 8633, 1024, 20, 6, 1⟩, ⟨8633, 8649, 1024, 20, 6, 1⟩,
   ⟨8649, 8665, 1024, 20, 6, 1⟩, ⟨8665, 8681, 1024, 20, 6, 1⟩, ⟨8681, 8697, 1024, 20, 6, 1⟩,
   ⟨8697, 8713, 1024, 20, 6, 1⟩, ⟨8713, 8729, 1024, 20, 6, 1⟩, ⟨8729, 8745, 1024, 20, 6, 1⟩,
   ⟨8745, 8761, 1024, 20, 6, 1⟩, ⟨8761, 8777, 1024, 20, 6, 1⟩, ⟨8777, 8793, 1024, 20, 6, 1⟩,
   ⟨8793, 8809, 1024, 20, 6, 1⟩, ⟨8809, 8825, 1024, 20, 6, 1⟩, ⟨8825, 8841, 1024, 20, 6, 1⟩,
   ⟨8841, 8857, 1024, 20, 6, 1⟩, ⟨8857, 8873, 1024, 20, 6, 1⟩, ⟨8873, 8889, 1024, 20, 6, 1⟩,
   ⟨8889, 8905, 1024, 20, 6, 1⟩, ⟨8905, 8921, 1024, 20, 6, 1⟩, ⟨8921, 8937, 1024, 20, 6, 1⟩,
   ⟨8937, 8953, 1024, 20, 6, 1⟩, ⟨8953, 8969, 1024, 20, 6, 1⟩, ⟨8969, 8985, 1024, 20, 6, 1⟩,
   ⟨8985, 9001, 1024, 20, 6, 1⟩, ⟨9001, 9017, 1024, 20, 6, 1⟩, ⟨9017, 9033, 1024, 20, 6, 1⟩,
   ⟨9033, 9049, 1024, 20, 6, 1⟩, ⟨9049, 9065, 1024, 20, 6, 1⟩, ⟨9065, 9081, 1024, 20, 6, 1⟩,
   ⟨9081, 9097, 1024, 20, 6, 1⟩, ⟨9097, 9113, 1024, 20, 6, 1⟩, ⟨9113, 9129, 1024, 20, 6, 1⟩,
   ⟨9129, 9145, 1024, 20, 6, 1⟩, ⟨9145, 9161, 1024, 20, 6, 1⟩, ⟨9161, 9177, 1024, 20, 6, 1⟩,
   ⟨9177, 9193, 1024, 20, 6, 1⟩, ⟨9193, 9209, 1024, 20, 6, 1⟩, ⟨9209, 9225, 1024, 20, 6, 1⟩,
   ⟨9225, 9241, 1024, 20, 6, 1⟩, ⟨9241, 9257, 1024, 20, 6, 1⟩, ⟨9257, 9273, 1024, 20, 6, 1⟩,
   ⟨9273, 9289, 1024, 20, 6, 1⟩, ⟨9289, 9305, 1024, 20, 6, 1⟩, ⟨9305, 9321, 1024, 20, 6, 1⟩,
   ⟨9321, 9337, 1024, 20, 6, 1⟩, ⟨9337, 9353, 1024, 20, 6, 1⟩, ⟨9353, 9369, 1024, 20, 6, 1⟩,
   ⟨9369, 9385, 1024, 20, 6, 1⟩, ⟨9385, 9401, 1024, 20, 6, 1⟩, ⟨9401, 9417, 1024, 20, 6, 1⟩,
   ⟨9417, 9433, 1024, 20, 6, 1⟩, ⟨9433, 9449, 1024, 20, 6, 1⟩, ⟨9449, 9465, 1024, 20, 6, 1⟩,
   ⟨9465, 9481, 1024, 20, 6, 1⟩, ⟨9481, 9497, 1024, 20, 6, 1⟩, ⟨9497, 9513, 1024, 20, 6, 1⟩,
   ⟨9513, 9529, 1024, 20, 6, 1⟩, ⟨9529, 9545, 1024, 20, 6, 1⟩, ⟨9545, 9561, 1024, 20, 6, 1⟩]
def pcp044_ev4_s1_boxes_c5 : List EvenFastBox :=
  [⟨9561, 9577, 1024, 20, 6, 1⟩, ⟨9577, 9593, 1024, 20, 6, 1⟩, ⟨9593, 9609, 1024, 20, 6, 1⟩,
   ⟨9609, 9625, 1024, 20, 6, 1⟩, ⟨9625, 9641, 1024, 20, 6, 1⟩, ⟨9641, 9657, 1024, 20, 6, 1⟩,
   ⟨9657, 9673, 1024, 20, 6, 1⟩, ⟨9673, 9689, 1024, 20, 6, 1⟩, ⟨9689, 9705, 1024, 20, 6, 1⟩,
   ⟨9705, 9721, 1024, 20, 6, 1⟩, ⟨9721, 9737, 1024, 20, 6, 1⟩, ⟨9737, 9753, 1024, 20, 6, 1⟩,
   ⟨9753, 9769, 1024, 20, 6, 1⟩, ⟨9769, 9785, 1024, 20, 6, 1⟩, ⟨9785, 9801, 1024, 20, 6, 1⟩,
   ⟨9801, 9817, 1024, 20, 6, 1⟩, ⟨9817, 9833, 1024, 20, 6, 1⟩, ⟨9833, 9849, 1024, 20, 6, 1⟩,
   ⟨9849, 9865, 1024, 20, 6, 1⟩, ⟨9865, 9881, 1024, 20, 6, 1⟩, ⟨9881, 9897, 1024, 20, 6, 1⟩,
   ⟨9897, 9913, 1024, 20, 6, 1⟩, ⟨9913, 9929, 1024, 20, 6, 1⟩, ⟨9929, 9945, 1024, 20, 6, 1⟩,
   ⟨9945, 9961, 1024, 20, 6, 1⟩, ⟨9961, 9977, 1024, 20, 6, 1⟩, ⟨9977, 9993, 1024, 20, 6, 1⟩,
   ⟨9993, 10009, 1024, 20, 6, 1⟩, ⟨10009, 10025, 1024, 20, 6, 1⟩, ⟨10025, 10041, 1024, 20, 6, 1⟩,
   ⟨10041, 10057, 1024, 20, 6, 1⟩, ⟨10057, 10073, 1024, 20, 6, 1⟩, ⟨10073, 10089, 1024, 20, 6, 1⟩,
   ⟨10089, 10105, 1024, 20, 6, 1⟩, ⟨10105, 10121, 1024, 20, 6, 1⟩, ⟨10121, 10137, 1024, 20, 6, 1⟩,
   ⟨10137, 10153, 1024, 20, 6, 1⟩, ⟨10153, 10169, 1024, 20, 6, 1⟩, ⟨10169, 10185, 1024, 20, 6, 1⟩,
   ⟨10185, 10201, 1024, 20, 6, 1⟩, ⟨10201, 10217, 1024, 20, 6, 1⟩, ⟨10217, 10233, 1024, 20, 6, 1⟩,
   ⟨10233, 10249, 1024, 20, 6, 1⟩, ⟨10249, 10265, 1024, 19, 6, 1⟩, ⟨10265, 10281, 1024, 19, 6, 1⟩,
   ⟨10281, 10297, 1024, 19, 5, 1⟩, ⟨10297, 10313, 1024, 19, 5, 1⟩, ⟨10313, 10329, 1024, 19, 5, 1⟩,
   ⟨10329, 10361, 1024, 19, 7, 2⟩, ⟨10361, 10393, 1024, 19, 6, 2⟩, ⟨10393, 10425, 1024, 19, 6, 2⟩,
   ⟨10425, 10457, 1024, 19, 7, 1⟩, ⟨10457, 10489, 1024, 19, 6, 1⟩, ⟨10489, 10521, 1024, 19, 6, 1⟩,
   ⟨10521, 10553, 1024, 19, 6, 1⟩, ⟨10553, 10585, 1024, 19, 6, 1⟩, ⟨10585, 10617, 1024, 19, 6, 1⟩,
   ⟨10617, 10649, 1024, 19, 5, 1⟩, ⟨10649, 10681, 1024, 19, 5, 1⟩, ⟨10681, 10713, 1024, 19, 5, 1⟩]
def pcp044_ev4_s1_boxes_c6 : List EvenFastBox :=
  [⟨10713, 10745, 1024, 19, 5, 1⟩, ⟨10745, 10777, 1024, 19, 5, 1⟩, ⟨10777, 10809, 1024, 19, 5, 1⟩,
   ⟨10809, 10841, 1024, 19, 5, 1⟩, ⟨10841, 10873, 1024, 19, 5, 1⟩, ⟨10873, 10905, 1024, 19, 5, 1⟩,
   ⟨10905, 10937, 1024, 19, 5, 1⟩, ⟨10937, 10969, 1024, 19, 5, 1⟩, ⟨10969, 11001, 1024, 19, 5, 1⟩,
   ⟨11001, 11033, 1024, 19, 5, 1⟩, ⟨11033, 11065, 1024, 19, 5, 1⟩, ⟨11065, 11097, 1024, 19, 5, 1⟩,
   ⟨11097, 11129, 1024, 19, 5, 1⟩, ⟨11129, 11161, 1024, 19, 5, 1⟩, ⟨11161, 11193, 1024, 19, 5, 1⟩,
   ⟨11193, 11225, 1024, 19, 5, 1⟩, ⟨11225, 11289, 1024, 19, 6, 2⟩, ⟨11289, 11353, 1024, 19, 6, 1⟩,
   ⟨11353, 11417, 1024, 19, 5, 1⟩, ⟨11417, 11481, 1024, 19, 5, 1⟩, ⟨11481, 11545, 1024, 19, 5, 1⟩,
   ⟨11545, 11609, 1024, 19, 5, 1⟩, ⟨11609, 11673, 1024, 19, 5, 1⟩, ⟨11673, 11737, 1024, 19, 5, 1⟩,
   ⟨11737, 11801, 1024, 19, 5, 1⟩, ⟨11801, 11865, 1024, 19, 4, 1⟩, ⟨11865, 11929, 1024, 19, 4, 1⟩,
   ⟨11929, 11993, 1024, 19, 4, 1⟩, ⟨11993, 12057, 1024, 19, 4, 1⟩, ⟨12057, 12121, 1024, 19, 4, 1⟩,
   ⟨12121, 12185, 1024, 19, 4, 1⟩, ⟨12185, 12249, 1024, 19, 4, 1⟩, ⟨12249, 12313, 1024, 19, 4, 1⟩,
   ⟨12313, 12377, 1024, 18, 4, 1⟩, ⟨12377, 12441, 1024, 18, 4, 1⟩, ⟨12441, 12505, 1024, 18, 4, 1⟩,
   ⟨12505, 12569, 1024, 18, 4, 1⟩, ⟨12569, 12633, 1024, 18, 4, 1⟩, ⟨12633, 12697, 1024, 18, 4, 1⟩,
   ⟨12697, 12825, 1024, 18, 5, 1⟩, ⟨12825, 12953, 1024, 18, 5, 1⟩, ⟨12953, 13081, 1024, 18, 4, 1⟩,
   ⟨13081, 13209, 1024, 18, 4, 1⟩, ⟨13209, 13337, 1024, 18, 4, 1⟩, ⟨13337, 13465, 1024, 18, 4, 1⟩,
   ⟨13465, 13593, 1024, 18, 4, 1⟩, ⟨13593, 13721, 1024, 18, 4, 1⟩, ⟨13721, 13849, 1024, 18, 4, 1⟩,
   ⟨13849, 13977, 1024, 18, 4, 1⟩, ⟨13977, 14105, 1024, 18, 4, 1⟩, ⟨14105, 14233, 1024, 18, 4, 1⟩,
   ⟨14233, 14361, 1024, 18, 4, 1⟩, ⟨14361, 14489, 1024, 17, 4, 1⟩, ⟨14489, 14617, 1024, 17, 4, 1⟩,
   ⟨14617, 14745, 1024, 17, 3, 1⟩, ⟨14745, 14873, 1024, 17, 3, 1⟩, ⟨14873, 15001, 1024, 17, 3, 1⟩,
   ⟨15001, 15129, 1024, 17, 3, 1⟩, ⟨15129, 15257, 1024, 17, 3, 1⟩, ⟨15257, 15385, 1024, 17, 3, 1⟩]
def pcp044_ev4_s1_boxes_c7 : List EvenFastBox :=
  [⟨15385, 15641, 1024, 17, 5, 1⟩, ⟨15641, 15897, 1024, 17, 4, 1⟩, ⟨15897, 16153, 1024, 17, 4, 1⟩,
   ⟨16153, 16409, 1024, 17, 4, 1⟩, ⟨16409, 16665, 1024, 16, 4, 1⟩, ⟨16665, 16921, 1024, 16, 4, 1⟩,
   ⟨16921, 17177, 1024, 16, 3, 1⟩, ⟨17177, 17433, 1024, 16, 3, 1⟩, ⟨17433, 17689, 1024, 16, 3, 1⟩,
   ⟨17689, 17945, 1024, 16, 3, 1⟩, ⟨17945, 18201, 1024, 16, 3, 1⟩, ⟨18201, 18457, 1024, 16, 3, 1⟩,
   ⟨18457, 18713, 1024, 15, 3, 1⟩, ⟨18713, 18969, 1024, 15, 3, 1⟩, ⟨18969, 19225, 1024, 15, 3, 1⟩,
   ⟨19225, 19481, 1024, 15, 3, 1⟩, ⟨19481, 19737, 1024, 15, 3, 1⟩, ⟨19737, 19993, 1024, 15, 3, 1⟩,
   ⟨19993, 20249, 1024, 15, 3, 1⟩, ⟨20249, 20505, 1024, 15, 3, 1⟩, ⟨20505, 20761, 1024, 14, 3, 1⟩,
   ⟨20761, 21273, 1024, 14, 4, 1⟩, ⟨21273, 21785, 1024, 14, 4, 1⟩, ⟨21785, 22297, 1024, 14, 3, 1⟩,
   ⟨22297, 22809, 1024, 14, 3, 1⟩, ⟨22809, 23321, 1024, 13, 3, 1⟩, ⟨23321, 23833, 1024, 13, 3, 1⟩,
   ⟨23833, 24345, 1024, 13, 3, 1⟩, ⟨24345, 24857, 1024, 13, 3, 1⟩, ⟨24857, 25369, 1024, 12, 3, 1⟩,
   ⟨25369, 25881, 1024, 12, 3, 1⟩, ⟨25881, 26393, 1024, 12, 3, 1⟩, ⟨26393, 26905, 1024, 12, 3, 1⟩,
   ⟨26905, 27417, 1024, 11, 3, 1⟩, ⟨27417, 27929, 1024, 11, 3, 1⟩, ⟨27929, 28441, 1024, 11, 3, 1⟩,
   ⟨28441, 28953, 1024, 11, 3, 1⟩, ⟨28953, 29465, 1024, 10, 3, 1⟩, ⟨29465, 29977, 1024, 10, 3, 1⟩,
   ⟨29977, 30489, 1024, 10, 3, 1⟩, ⟨30489, 31001, 1024, 10, 3, 1⟩, ⟨31001, 31513, 1024, 9, 2, 1⟩,
   ⟨31513, 32537, 1024, 9, 4, 1⟩, ⟨32537, 33561, 1024, 9, 3, 1⟩, ⟨33561, 34585, 1024, 8, 3, 1⟩,
   ⟨34585, 35609, 1024, 8, 3, 1⟩, ⟨35609, 36633, 1024, 7, 3, 1⟩, ⟨36633, 37657, 1024, 7, 3, 1⟩,
   ⟨37657, 38681, 1024, 6, 3, 1⟩, ⟨38681, 39705, 1024, 6, 3, 1⟩, ⟨39705, 40729, 1024, 5, 3, 1⟩,
   ⟨40729, 41753, 1024, 5, 3, 1⟩, ⟨41753, 42777, 1024, 4, 3, 1⟩, ⟨42777, 43801, 1024, 4, 3, 1⟩,
   ⟨43801, 44825, 1024, 3, 3, 1⟩, ⟨44825, 45849, 1024, 3, 2, 1⟩, ⟨45849, 46873, 1024, 2, 2, 1⟩,
   ⟨46873, 47897, 1024, 2, 2, 1⟩, ⟨47897, 49152, 1024, 1, 1, 1⟩]
def pcp044_ev4_s1_boxes : List EvenFastBox :=
  pcp044_ev4_s1_boxes_c0 ++ pcp044_ev4_s1_boxes_c1 ++ pcp044_ev4_s1_boxes_c2 ++
  pcp044_ev4_s1_boxes_c3 ++ pcp044_ev4_s1_boxes_c4 ++ pcp044_ev4_s1_boxes_c5 ++
  pcp044_ev4_s1_boxes_c6 ++ pcp044_ev4_s1_boxes_c7
private theorem pcp044_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      6609 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      5451 1024 (pcp044_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_59 <|
  hr
private theorem pcp044_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      7161 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      6609 1024 (pcp044_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_119 <|
  hr
private theorem pcp044_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      7657 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      7161 1024 (pcp044_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_179 <|
  hr
private theorem pcp044_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      8601 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      7657 1024 (pcp044_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_239 <|
  hr
private theorem pcp044_ev4_s1_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      9561 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      8601 1024 (pcp044_ev4_s1_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_299 <|
  hr
private theorem pcp044_ev4_s1_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      10713 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      9561 1024 (pcp044_ev4_s1_boxes_c5 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_316 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_317 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_318 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_319 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_320 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_321 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_322 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_323 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_324 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_325 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_326 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_327 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_328 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_329 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_330 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_331 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_332 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_333 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_334 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_335 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_336 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_337 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_338 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_339 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_340 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_341 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_342 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_343 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_344 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_345 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_346 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_347 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_348 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_349 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_350 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_351 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_352 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_353 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_354 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_355 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_356 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_357 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_358 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_359 <|
  hr
private theorem pcp044_ev4_s1_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      15385 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      10713 1024 (pcp044_ev4_s1_boxes_c6 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_360 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_361 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_362 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_363 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_364 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_365 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_366 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_367 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_368 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_369 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_370 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_371 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_372 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_373 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_374 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_375 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_376 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_377 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_378 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_379 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_380 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_381 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_382 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_383 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_384 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_385 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_386 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_387 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_388 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_389 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_390 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_391 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_392 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_393 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_394 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_395 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_396 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_397 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_398 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_399 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_400 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_401 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_402 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_403 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_404 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_405 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_406 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_407 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_408 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_409 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_410 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_411 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_412 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_413 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_414 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_415 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_416 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_417 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_418 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_419 <|
  hr
private theorem pcp044_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      15385 1024 pcp044_ev4_s1_boxes_c7 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_420 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_421 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_422 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_423 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_424 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_425 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_426 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_427 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_428 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_429 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_430 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_431 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_432 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_433 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_434 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_435 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_436 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_437 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_438 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_439 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_440 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_441 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_442 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_443 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_444 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_445 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_446 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_447 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_448 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_449 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_450 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_451 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_452 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_453 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_454 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_455 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_456 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_457 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_458 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_459 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_460 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_461 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_462 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_463 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_464 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_465 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_466 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_467 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_468 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_469 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_470 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_471 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_472 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_473 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_474 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_475 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_476 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_477 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp044_ev4_s1_478 <|
  checkEvenSegFast_nil (by decide)
theorem pcp044_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp044_m11 pcp044_m12 pcp044_m22
      pcp044_m11Col pcp044_m12Col pcp044_m22Col
      pcp044_hsI pcp044_hσI pcp044_heI
      4 48 1 49152 1024
      5451 1024 pcp044_ev4_s1_boxes = true :=
  pcp044_ev4_s1_ok_s0 <|
  pcp044_ev4_s1_ok_s1 <|
  pcp044_ev4_s1_ok_s2 <|
  pcp044_ev4_s1_ok_s3 <|
  pcp044_ev4_s1_ok_s4 <|
  pcp044_ev4_s1_ok_s5 <|
  pcp044_ev4_s1_ok_s6 <|
  pcp044_ev4_s1_ok_last

theorem pcp044_ev4_s1 :
    OnRect 1030 1034 2685 2705 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 4
        5451 1024 49152 1024) :=
  pcp044_evenSeg 4 5451 1024 (by decide) 49152 1024 (by decide)
    pcp044_ev4_s1_boxes rfl pcp044_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
