/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Even Continuum Chunk 2 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_ev4_s0_0 :
    pcp042_evBoxOk 4
      ⟨640, 641, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_1 :
    pcp042_evBoxOk 4
      ⟨641, 643, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_2 :
    pcp042_evBoxOk 4
      ⟨643, 647, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_3 :
    pcp042_evBoxOk 4
      ⟨647, 651, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_4 :
    pcp042_evBoxOk 4
      ⟨651, 655, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_5 :
    pcp042_evBoxOk 4
      ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_6 :
    pcp042_evBoxOk 4
      ⟨659, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_7 :
    pcp042_evBoxOk 4
      ⟨663, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_8 :
    pcp042_evBoxOk 4
      ⟨667, 671, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_9 :
    pcp042_evBoxOk 4
      ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_10 :
    pcp042_evBoxOk 4
      ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_11 :
    pcp042_evBoxOk 4
      ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_12 :
    pcp042_evBoxOk 4
      ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_13 :
    pcp042_evBoxOk 4
      ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_14 :
    pcp042_evBoxOk 4
      ⟨681, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_15 :
    pcp042_evBoxOk 4
      ⟨683, 685, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_16 :
    pcp042_evBoxOk 4
      ⟨685, 686, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_17 :
    pcp042_evBoxOk 4
      ⟨686, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_18 :
    pcp042_evBoxOk 4
      ⟨687, 688, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_19 :
    pcp042_evBoxOk 4
      ⟨688, 689, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_20 :
    pcp042_evBoxOk 4
      ⟨1378, 1379, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_21 :
    pcp042_evBoxOk 4
      ⟨1379, 1380, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_22 :
    pcp042_evBoxOk 4
      ⟨1380, 1381, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_23 :
    pcp042_evBoxOk 4
      ⟨2762, 2763, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_24 :
    pcp042_evBoxOk 4
      ⟨2763, 2764, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s0_25 :
    pcp042_evBoxOk 4
      ⟨5528, 5529, 1024, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp042_ev4_s0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 8, 2⟩, ⟨641, 643, 128, 22, 5, 1⟩, ⟨643, 647, 128, 22, 5, 1⟩,
   ⟨647, 651, 128, 22, 5, 1⟩, ⟨651, 655, 128, 22, 5, 1⟩, ⟨655, 659, 128, 22, 6, 1⟩,
   ⟨659, 663, 128, 22, 6, 1⟩, ⟨663, 667, 128, 22, 6, 1⟩, ⟨667, 671, 128, 22, 7, 1⟩,
   ⟨671, 673, 128, 22, 6, 1⟩, ⟨673, 675, 128, 22, 6, 1⟩, ⟨675, 677, 128, 22, 6, 1⟩,
   ⟨677, 679, 128, 22, 6, 1⟩, ⟨679, 681, 128, 22, 7, 1⟩, ⟨681, 683, 128, 22, 7, 1⟩,
   ⟨683, 685, 128, 22, 7, 2⟩, ⟨685, 686, 128, 22, 7, 1⟩, ⟨686, 687, 128, 22, 7, 1⟩,
   ⟨687, 688, 128, 22, 7, 2⟩, ⟨688, 689, 128, 22, 7, 2⟩, ⟨1378, 1379, 256, 26, 7, 2⟩,
   ⟨1379, 1380, 256, 26, 7, 2⟩, ⟨1380, 1381, 256, 26, 8, 2⟩, ⟨2762, 2763, 512, 26, 8, 2⟩,
   ⟨2763, 2764, 512, 26, 8, 2⟩, ⟨5528, 5529, 1024, 26, 9, 2⟩]
theorem pcp042_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 5529 1024 640 128 pcp042_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s0_25 <|
  checkEvenSegFast_nil (by decide)

theorem pcp042_ev4_s0 :
    OnRect 8228 8240 21405 21555 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 4
        640 128 5529 1024) :=
  pcp042_evenSeg 4 640 128 (by decide) 5529 1024 (by decide)
    pcp042_ev4_s0_boxes rfl pcp042_ev4_s0_ok

theorem pcp042_ev4_s1_0 :
    pcp042_evBoxOk 4
      ⟨5577, 5579, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_1 :
    pcp042_evBoxOk 4
      ⟨5579, 5583, 1024, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_2 :
    pcp042_evBoxOk 4
      ⟨5583, 5591, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_3 :
    pcp042_evBoxOk 4
      ⟨5591, 5599, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_4 :
    pcp042_evBoxOk 4
      ⟨5599, 5607, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_5 :
    pcp042_evBoxOk 4
      ⟨5607, 5615, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_6 :
    pcp042_evBoxOk 4
      ⟨5615, 5631, 1024, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_7 :
    pcp042_evBoxOk 4
      ⟨5631, 5647, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_8 :
    pcp042_evBoxOk 4
      ⟨5647, 5663, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_9 :
    pcp042_evBoxOk 4
      ⟨5663, 5679, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_10 :
    pcp042_evBoxOk 4
      ⟨5679, 5695, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_11 :
    pcp042_evBoxOk 4
      ⟨5695, 5711, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_12 :
    pcp042_evBoxOk 4
      ⟨5711, 5727, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_13 :
    pcp042_evBoxOk 4
      ⟨5727, 5743, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_14 :
    pcp042_evBoxOk 4
      ⟨5743, 5759, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_15 :
    pcp042_evBoxOk 4
      ⟨5759, 5791, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_16 :
    pcp042_evBoxOk 4
      ⟨5791, 5823, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_17 :
    pcp042_evBoxOk 4
      ⟨5823, 5855, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_18 :
    pcp042_evBoxOk 4
      ⟨5855, 5887, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_19 :
    pcp042_evBoxOk 4
      ⟨5887, 5919, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_20 :
    pcp042_evBoxOk 4
      ⟨5919, 5951, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_21 :
    pcp042_evBoxOk 4
      ⟨5951, 5983, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_22 :
    pcp042_evBoxOk 4
      ⟨5983, 6015, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_23 :
    pcp042_evBoxOk 4
      ⟨6015, 6047, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_24 :
    pcp042_evBoxOk 4
      ⟨6047, 6079, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_25 :
    pcp042_evBoxOk 4
      ⟨6079, 6111, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_26 :
    pcp042_evBoxOk 4
      ⟨6111, 6143, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_27 :
    pcp042_evBoxOk 4
      ⟨6143, 6175, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_28 :
    pcp042_evBoxOk 4
      ⟨6175, 6207, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_29 :
    pcp042_evBoxOk 4
      ⟨6207, 6239, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_30 :
    pcp042_evBoxOk 4
      ⟨6239, 6271, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_31 :
    pcp042_evBoxOk 4
      ⟨6271, 6303, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_32 :
    pcp042_evBoxOk 4
      ⟨6303, 6335, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_33 :
    pcp042_evBoxOk 4
      ⟨6335, 6367, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_34 :
    pcp042_evBoxOk 4
      ⟨6367, 6399, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_35 :
    pcp042_evBoxOk 4
      ⟨6399, 6431, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_36 :
    pcp042_evBoxOk 4
      ⟨6431, 6463, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_37 :
    pcp042_evBoxOk 4
      ⟨6463, 6495, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_38 :
    pcp042_evBoxOk 4
      ⟨6495, 6527, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_39 :
    pcp042_evBoxOk 4
      ⟨6527, 6559, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_40 :
    pcp042_evBoxOk 4
      ⟨6559, 6591, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_41 :
    pcp042_evBoxOk 4
      ⟨6591, 6623, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_42 :
    pcp042_evBoxOk 4
      ⟨6623, 6655, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_43 :
    pcp042_evBoxOk 4
      ⟨6655, 6687, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_44 :
    pcp042_evBoxOk 4
      ⟨6687, 6719, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_45 :
    pcp042_evBoxOk 4
      ⟨6719, 6751, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_46 :
    pcp042_evBoxOk 4
      ⟨6751, 6783, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_47 :
    pcp042_evBoxOk 4
      ⟨6783, 6815, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_48 :
    pcp042_evBoxOk 4
      ⟨6815, 6847, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_49 :
    pcp042_evBoxOk 4
      ⟨6847, 6879, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_50 :
    pcp042_evBoxOk 4
      ⟨6879, 6911, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_51 :
    pcp042_evBoxOk 4
      ⟨6911, 6943, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_52 :
    pcp042_evBoxOk 4
      ⟨6943, 6975, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_53 :
    pcp042_evBoxOk 4
      ⟨6975, 7007, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_54 :
    pcp042_evBoxOk 4
      ⟨7007, 7039, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_55 :
    pcp042_evBoxOk 4
      ⟨7039, 7071, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_56 :
    pcp042_evBoxOk 4
      ⟨7071, 7103, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_57 :
    pcp042_evBoxOk 4
      ⟨7103, 7119, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_58 :
    pcp042_evBoxOk 4
      ⟨7119, 7135, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_59 :
    pcp042_evBoxOk 4
      ⟨7135, 7151, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_60 :
    pcp042_evBoxOk 4
      ⟨7151, 7167, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_61 :
    pcp042_evBoxOk 4
      ⟨7167, 7183, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_62 :
    pcp042_evBoxOk 4
      ⟨7183, 7199, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_63 :
    pcp042_evBoxOk 4
      ⟨7199, 7215, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_64 :
    pcp042_evBoxOk 4
      ⟨7215, 7231, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_65 :
    pcp042_evBoxOk 4
      ⟨7231, 7247, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_66 :
    pcp042_evBoxOk 4
      ⟨7247, 7263, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_67 :
    pcp042_evBoxOk 4
      ⟨7263, 7279, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_68 :
    pcp042_evBoxOk 4
      ⟨7279, 7295, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_69 :
    pcp042_evBoxOk 4
      ⟨7295, 7311, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_70 :
    pcp042_evBoxOk 4
      ⟨7311, 7327, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_71 :
    pcp042_evBoxOk 4
      ⟨7327, 7343, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_72 :
    pcp042_evBoxOk 4
      ⟨7343, 7359, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_73 :
    pcp042_evBoxOk 4
      ⟨7359, 7375, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_74 :
    pcp042_evBoxOk 4
      ⟨7375, 7391, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_75 :
    pcp042_evBoxOk 4
      ⟨7391, 7407, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_76 :
    pcp042_evBoxOk 4
      ⟨7407, 7423, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_77 :
    pcp042_evBoxOk 4
      ⟨7423, 7439, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_78 :
    pcp042_evBoxOk 4
      ⟨7439, 7455, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_79 :
    pcp042_evBoxOk 4
      ⟨7455, 7471, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_80 :
    pcp042_evBoxOk 4
      ⟨7471, 7487, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_81 :
    pcp042_evBoxOk 4
      ⟨7487, 7503, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_82 :
    pcp042_evBoxOk 4
      ⟨7503, 7519, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_83 :
    pcp042_evBoxOk 4
      ⟨7519, 7535, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_84 :
    pcp042_evBoxOk 4
      ⟨7535, 7551, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_85 :
    pcp042_evBoxOk 4
      ⟨7551, 7567, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_86 :
    pcp042_evBoxOk 4
      ⟨7567, 7583, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_87 :
    pcp042_evBoxOk 4
      ⟨7583, 7599, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_88 :
    pcp042_evBoxOk 4
      ⟨7599, 7615, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_89 :
    pcp042_evBoxOk 4
      ⟨7615, 7631, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_90 :
    pcp042_evBoxOk 4
      ⟨7631, 7647, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_91 :
    pcp042_evBoxOk 4
      ⟨7647, 7663, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_92 :
    pcp042_evBoxOk 4
      ⟨7663, 7679, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_93 :
    pcp042_evBoxOk 4
      ⟨7679, 7695, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_94 :
    pcp042_evBoxOk 4
      ⟨7695, 7711, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_95 :
    pcp042_evBoxOk 4
      ⟨7711, 7727, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_96 :
    pcp042_evBoxOk 4
      ⟨7727, 7743, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_97 :
    pcp042_evBoxOk 4
      ⟨7743, 7759, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_98 :
    pcp042_evBoxOk 4
      ⟨7759, 7775, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_99 :
    pcp042_evBoxOk 4
      ⟨7775, 7791, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_100 :
    pcp042_evBoxOk 4
      ⟨7791, 7807, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_101 :
    pcp042_evBoxOk 4
      ⟨7807, 7823, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_102 :
    pcp042_evBoxOk 4
      ⟨7823, 7839, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_103 :
    pcp042_evBoxOk 4
      ⟨7839, 7855, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_104 :
    pcp042_evBoxOk 4
      ⟨7855, 7871, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_105 :
    pcp042_evBoxOk 4
      ⟨7871, 7903, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_106 :
    pcp042_evBoxOk 4
      ⟨7903, 7935, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_107 :
    pcp042_evBoxOk 4
      ⟨7935, 7967, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_108 :
    pcp042_evBoxOk 4
      ⟨7967, 7999, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_109 :
    pcp042_evBoxOk 4
      ⟨7999, 8031, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_110 :
    pcp042_evBoxOk 4
      ⟨8031, 8063, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_111 :
    pcp042_evBoxOk 4
      ⟨8063, 8095, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_112 :
    pcp042_evBoxOk 4
      ⟨8095, 8127, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_113 :
    pcp042_evBoxOk 4
      ⟨8127, 8159, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_114 :
    pcp042_evBoxOk 4
      ⟨8159, 8191, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_115 :
    pcp042_evBoxOk 4
      ⟨8191, 8223, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_116 :
    pcp042_evBoxOk 4
      ⟨8223, 8255, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_117 :
    pcp042_evBoxOk 4
      ⟨8255, 8287, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_118 :
    pcp042_evBoxOk 4
      ⟨8287, 8319, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_119 :
    pcp042_evBoxOk 4
      ⟨8319, 8351, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_120 :
    pcp042_evBoxOk 4
      ⟨8351, 8383, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_121 :
    pcp042_evBoxOk 4
      ⟨8383, 8415, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_122 :
    pcp042_evBoxOk 4
      ⟨8415, 8447, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_123 :
    pcp042_evBoxOk 4
      ⟨8447, 8479, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_124 :
    pcp042_evBoxOk 4
      ⟨8479, 8511, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_125 :
    pcp042_evBoxOk 4
      ⟨8511, 8543, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_126 :
    pcp042_evBoxOk 4
      ⟨8543, 8575, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_127 :
    pcp042_evBoxOk 4
      ⟨8575, 8607, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_128 :
    pcp042_evBoxOk 4
      ⟨8607, 8639, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_129 :
    pcp042_evBoxOk 4
      ⟨8639, 8671, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_130 :
    pcp042_evBoxOk 4
      ⟨8671, 8703, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_131 :
    pcp042_evBoxOk 4
      ⟨8703, 8735, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_132 :
    pcp042_evBoxOk 4
      ⟨8735, 8767, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_133 :
    pcp042_evBoxOk 4
      ⟨8767, 8799, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_134 :
    pcp042_evBoxOk 4
      ⟨8799, 8831, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_135 :
    pcp042_evBoxOk 4
      ⟨8831, 8863, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_136 :
    pcp042_evBoxOk 4
      ⟨8863, 8895, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_137 :
    pcp042_evBoxOk 4
      ⟨8895, 8927, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_138 :
    pcp042_evBoxOk 4
      ⟨8927, 8959, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_139 :
    pcp042_evBoxOk 4
      ⟨8959, 8991, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_140 :
    pcp042_evBoxOk 4
      ⟨8991, 9023, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_141 :
    pcp042_evBoxOk 4
      ⟨9023, 9055, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_142 :
    pcp042_evBoxOk 4
      ⟨9055, 9087, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_143 :
    pcp042_evBoxOk 4
      ⟨9087, 9119, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_144 :
    pcp042_evBoxOk 4
      ⟨9119, 9151, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_145 :
    pcp042_evBoxOk 4
      ⟨9151, 9183, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_146 :
    pcp042_evBoxOk 4
      ⟨9183, 9215, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_147 :
    pcp042_evBoxOk 4
      ⟨9215, 9247, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_148 :
    pcp042_evBoxOk 4
      ⟨9247, 9279, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_149 :
    pcp042_evBoxOk 4
      ⟨9279, 9311, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_150 :
    pcp042_evBoxOk 4
      ⟨9311, 9343, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_151 :
    pcp042_evBoxOk 4
      ⟨9343, 9375, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_152 :
    pcp042_evBoxOk 4
      ⟨9375, 9407, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_153 :
    pcp042_evBoxOk 4
      ⟨9407, 9439, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_154 :
    pcp042_evBoxOk 4
      ⟨9439, 9471, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_155 :
    pcp042_evBoxOk 4
      ⟨9471, 9503, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_156 :
    pcp042_evBoxOk 4
      ⟨9503, 9535, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_157 :
    pcp042_evBoxOk 4
      ⟨9535, 9567, 1024, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_158 :
    pcp042_evBoxOk 4
      ⟨9567, 9599, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_159 :
    pcp042_evBoxOk 4
      ⟨9599, 9631, 1024, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_160 :
    pcp042_evBoxOk 4
      ⟨9631, 9663, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_161 :
    pcp042_evBoxOk 4
      ⟨9663, 9695, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_162 :
    pcp042_evBoxOk 4
      ⟨9695, 9711, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_163 :
    pcp042_evBoxOk 4
      ⟨9711, 9727, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_164 :
    pcp042_evBoxOk 4
      ⟨9727, 9743, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_165 :
    pcp042_evBoxOk 4
      ⟨9743, 9759, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_166 :
    pcp042_evBoxOk 4
      ⟨9759, 9775, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_167 :
    pcp042_evBoxOk 4
      ⟨9775, 9791, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_168 :
    pcp042_evBoxOk 4
      ⟨9791, 9807, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_169 :
    pcp042_evBoxOk 4
      ⟨9807, 9823, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_170 :
    pcp042_evBoxOk 4
      ⟨9823, 9839, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_171 :
    pcp042_evBoxOk 4
      ⟨9839, 9855, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_172 :
    pcp042_evBoxOk 4
      ⟨9855, 9871, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_173 :
    pcp042_evBoxOk 4
      ⟨9871, 9887, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_174 :
    pcp042_evBoxOk 4
      ⟨9887, 9903, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_175 :
    pcp042_evBoxOk 4
      ⟨9903, 9919, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_176 :
    pcp042_evBoxOk 4
      ⟨9919, 9935, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_177 :
    pcp042_evBoxOk 4
      ⟨9935, 9951, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_178 :
    pcp042_evBoxOk 4
      ⟨9951, 9967, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_179 :
    pcp042_evBoxOk 4
      ⟨9967, 9983, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_180 :
    pcp042_evBoxOk 4
      ⟨9983, 9999, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_181 :
    pcp042_evBoxOk 4
      ⟨9999, 10015, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_182 :
    pcp042_evBoxOk 4
      ⟨10015, 10031, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_183 :
    pcp042_evBoxOk 4
      ⟨10031, 10047, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_184 :
    pcp042_evBoxOk 4
      ⟨10047, 10063, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_185 :
    pcp042_evBoxOk 4
      ⟨10063, 10079, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_186 :
    pcp042_evBoxOk 4
      ⟨10079, 10095, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_187 :
    pcp042_evBoxOk 4
      ⟨10095, 10111, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_188 :
    pcp042_evBoxOk 4
      ⟨10111, 10127, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_189 :
    pcp042_evBoxOk 4
      ⟨10127, 10143, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_190 :
    pcp042_evBoxOk 4
      ⟨10143, 10159, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_191 :
    pcp042_evBoxOk 4
      ⟨10159, 10175, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_192 :
    pcp042_evBoxOk 4
      ⟨10175, 10191, 1024, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_193 :
    pcp042_evBoxOk 4
      ⟨10191, 10207, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_194 :
    pcp042_evBoxOk 4
      ⟨10207, 10223, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_195 :
    pcp042_evBoxOk 4
      ⟨10223, 10255, 1024, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_196 :
    pcp042_evBoxOk 4
      ⟨10255, 10287, 1024, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_197 :
    pcp042_evBoxOk 4
      ⟨10287, 10319, 1024, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_198 :
    pcp042_evBoxOk 4
      ⟨10319, 10351, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_199 :
    pcp042_evBoxOk 4
      ⟨10351, 10383, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_200 :
    pcp042_evBoxOk 4
      ⟨10383, 10415, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_201 :
    pcp042_evBoxOk 4
      ⟨10415, 10447, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_202 :
    pcp042_evBoxOk 4
      ⟨10447, 10479, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_203 :
    pcp042_evBoxOk 4
      ⟨10479, 10511, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_204 :
    pcp042_evBoxOk 4
      ⟨10511, 10543, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_205 :
    pcp042_evBoxOk 4
      ⟨10543, 10575, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_206 :
    pcp042_evBoxOk 4
      ⟨10575, 10607, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_207 :
    pcp042_evBoxOk 4
      ⟨10607, 10639, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_208 :
    pcp042_evBoxOk 4
      ⟨10639, 10671, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_209 :
    pcp042_evBoxOk 4
      ⟨10671, 10703, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_210 :
    pcp042_evBoxOk 4
      ⟨10703, 10735, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_211 :
    pcp042_evBoxOk 4
      ⟨10735, 10767, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_212 :
    pcp042_evBoxOk 4
      ⟨10767, 10799, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_213 :
    pcp042_evBoxOk 4
      ⟨10799, 10831, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_214 :
    pcp042_evBoxOk 4
      ⟨10831, 10863, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_215 :
    pcp042_evBoxOk 4
      ⟨10863, 10895, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_216 :
    pcp042_evBoxOk 4
      ⟨10895, 10927, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_217 :
    pcp042_evBoxOk 4
      ⟨10927, 10959, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_218 :
    pcp042_evBoxOk 4
      ⟨10959, 11023, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_219 :
    pcp042_evBoxOk 4
      ⟨11023, 11087, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_220 :
    pcp042_evBoxOk 4
      ⟨11087, 11151, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_221 :
    pcp042_evBoxOk 4
      ⟨11151, 11215, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_222 :
    pcp042_evBoxOk 4
      ⟨11215, 11279, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_223 :
    pcp042_evBoxOk 4
      ⟨11279, 11343, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_224 :
    pcp042_evBoxOk 4
      ⟨11343, 11407, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_225 :
    pcp042_evBoxOk 4
      ⟨11407, 11471, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_226 :
    pcp042_evBoxOk 4
      ⟨11471, 11535, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_227 :
    pcp042_evBoxOk 4
      ⟨11535, 11599, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_228 :
    pcp042_evBoxOk 4
      ⟨11599, 11663, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_229 :
    pcp042_evBoxOk 4
      ⟨11663, 11727, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_230 :
    pcp042_evBoxOk 4
      ⟨11727, 11791, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_231 :
    pcp042_evBoxOk 4
      ⟨11791, 11855, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_232 :
    pcp042_evBoxOk 4
      ⟨11855, 11919, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_233 :
    pcp042_evBoxOk 4
      ⟨11919, 11983, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_234 :
    pcp042_evBoxOk 4
      ⟨11983, 12047, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_235 :
    pcp042_evBoxOk 4
      ⟨12047, 12111, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_236 :
    pcp042_evBoxOk 4
      ⟨12111, 12175, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_237 :
    pcp042_evBoxOk 4
      ⟨12175, 12303, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_238 :
    pcp042_evBoxOk 4
      ⟨12303, 12431, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_239 :
    pcp042_evBoxOk 4
      ⟨12431, 12559, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_240 :
    pcp042_evBoxOk 4
      ⟨12559, 12687, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_241 :
    pcp042_evBoxOk 4
      ⟨12687, 12815, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_242 :
    pcp042_evBoxOk 4
      ⟨12815, 12943, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_243 :
    pcp042_evBoxOk 4
      ⟨12943, 13071, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_244 :
    pcp042_evBoxOk 4
      ⟨13071, 13199, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_245 :
    pcp042_evBoxOk 4
      ⟨13199, 13327, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_246 :
    pcp042_evBoxOk 4
      ⟨13327, 13455, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_247 :
    pcp042_evBoxOk 4
      ⟨13455, 13583, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_248 :
    pcp042_evBoxOk 4
      ⟨13583, 13711, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_249 :
    pcp042_evBoxOk 4
      ⟨13711, 13839, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_250 :
    pcp042_evBoxOk 4
      ⟨13839, 13967, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_251 :
    pcp042_evBoxOk 4
      ⟨13967, 14095, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_252 :
    pcp042_evBoxOk 4
      ⟨14095, 14223, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_253 :
    pcp042_evBoxOk 4
      ⟨14223, 14351, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_254 :
    pcp042_evBoxOk 4
      ⟨14351, 14479, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_255 :
    pcp042_evBoxOk 4
      ⟨14479, 14735, 1024, 17, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_256 :
    pcp042_evBoxOk 4
      ⟨14735, 14991, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_257 :
    pcp042_evBoxOk 4
      ⟨14991, 15247, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_258 :
    pcp042_evBoxOk 4
      ⟨15247, 15503, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_259 :
    pcp042_evBoxOk 4
      ⟨15503, 15759, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_260 :
    pcp042_evBoxOk 4
      ⟨15759, 16015, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_261 :
    pcp042_evBoxOk 4
      ⟨16015, 16271, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_262 :
    pcp042_evBoxOk 4
      ⟨16271, 16527, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_263 :
    pcp042_evBoxOk 4
      ⟨16527, 16783, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_264 :
    pcp042_evBoxOk 4
      ⟨16783, 17039, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_265 :
    pcp042_evBoxOk 4
      ⟨17039, 17295, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_266 :
    pcp042_evBoxOk 4
      ⟨17295, 17551, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_267 :
    pcp042_evBoxOk 4
      ⟨17551, 17807, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_268 :
    pcp042_evBoxOk 4
      ⟨17807, 18063, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_269 :
    pcp042_evBoxOk 4
      ⟨18063, 18319, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_270 :
    pcp042_evBoxOk 4
      ⟨18319, 18575, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_271 :
    pcp042_evBoxOk 4
      ⟨18575, 18831, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_272 :
    pcp042_evBoxOk 4
      ⟨18831, 19343, 1024, 15, 5, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_273 :
    pcp042_evBoxOk 4
      ⟨19343, 19855, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_274 :
    pcp042_evBoxOk 4
      ⟨19855, 20367, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_275 :
    pcp042_evBoxOk 4
      ⟨20367, 20879, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_276 :
    pcp042_evBoxOk 4
      ⟨20879, 21391, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_277 :
    pcp042_evBoxOk 4
      ⟨21391, 21903, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_278 :
    pcp042_evBoxOk 4
      ⟨21903, 22415, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_279 :
    pcp042_evBoxOk 4
      ⟨22415, 22927, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_280 :
    pcp042_evBoxOk 4
      ⟨22927, 23439, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_281 :
    pcp042_evBoxOk 4
      ⟨23439, 23951, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_282 :
    pcp042_evBoxOk 4
      ⟨23951, 24463, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_283 :
    pcp042_evBoxOk 4
      ⟨24463, 24975, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_284 :
    pcp042_evBoxOk 4
      ⟨24975, 25487, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_285 :
    pcp042_evBoxOk 4
      ⟨25487, 25999, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_286 :
    pcp042_evBoxOk 4
      ⟨25999, 26511, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_287 :
    pcp042_evBoxOk 4
      ⟨26511, 27023, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_288 :
    pcp042_evBoxOk 4
      ⟨27023, 27535, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_289 :
    pcp042_evBoxOk 4
      ⟨27535, 28047, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_290 :
    pcp042_evBoxOk 4
      ⟨28047, 29071, 1024, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_291 :
    pcp042_evBoxOk 4
      ⟨29071, 30095, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_292 :
    pcp042_evBoxOk 4
      ⟨30095, 31119, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_293 :
    pcp042_evBoxOk 4
      ⟨31119, 32143, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_294 :
    pcp042_evBoxOk 4
      ⟨32143, 33167, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_295 :
    pcp042_evBoxOk 4
      ⟨33167, 34191, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_296 :
    pcp042_evBoxOk 4
      ⟨34191, 35215, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_297 :
    pcp042_evBoxOk 4
      ⟨35215, 36239, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_298 :
    pcp042_evBoxOk 4
      ⟨36239, 37263, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_299 :
    pcp042_evBoxOk 4
      ⟨37263, 38287, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_300 :
    pcp042_evBoxOk 4
      ⟨38287, 39311, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_301 :
    pcp042_evBoxOk 4
      ⟨39311, 40335, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_302 :
    pcp042_evBoxOk 4
      ⟨40335, 41359, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_303 :
    pcp042_evBoxOk 4
      ⟨41359, 42383, 1024, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_304 :
    pcp042_evBoxOk 4
      ⟨42383, 43407, 1024, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_305 :
    pcp042_evBoxOk 4
      ⟨43407, 44431, 1024, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_306 :
    pcp042_evBoxOk 4
      ⟨44431, 45455, 1024, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_307 :
    pcp042_evBoxOk 4
      ⟨45455, 46479, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_308 :
    pcp042_evBoxOk 4
      ⟨46479, 48527, 1024, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp042_ev4_s1_309 :
    pcp042_evBoxOk 4
      ⟨48527, 49152, 1024, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp042_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5577, 5579, 1024, 26, 8, 1⟩, ⟨5579, 5583, 1024, 26, 7, 2⟩, ⟨5583, 5591, 1024, 22, 7, 2⟩,
   ⟨5591, 5599, 1024, 22, 7, 2⟩, ⟨5599, 5607, 1024, 22, 7, 1⟩, ⟨5607, 5615, 1024, 22, 7, 1⟩,
   ⟨5615, 5631, 1024, 22, 8, 2⟩, ⟨5631, 5647, 1024, 22, 7, 2⟩, ⟨5647, 5663, 1024, 22, 7, 1⟩,
   ⟨5663, 5679, 1024, 22, 6, 1⟩, ⟨5679, 5695, 1024, 22, 6, 1⟩, ⟨5695, 5711, 1024, 22, 6, 1⟩,
   ⟨5711, 5727, 1024, 22, 6, 1⟩, ⟨5727, 5743, 1024, 22, 6, 1⟩, ⟨5743, 5759, 1024, 22, 6, 1⟩,
   ⟨5759, 5791, 1024, 22, 7, 2⟩, ⟨5791, 5823, 1024, 22, 7, 1⟩, ⟨5823, 5855, 1024, 22, 6, 1⟩,
   ⟨5855, 5887, 1024, 22, 6, 1⟩, ⟨5887, 5919, 1024, 22, 6, 1⟩, ⟨5919, 5951, 1024, 22, 6, 1⟩,
   ⟨5951, 5983, 1024, 22, 6, 1⟩, ⟨5983, 6015, 1024, 22, 6, 1⟩, ⟨6015, 6047, 1024, 22, 5, 1⟩,
   ⟨6047, 6079, 1024, 22, 5, 1⟩, ⟨6079, 6111, 1024, 22, 5, 1⟩, ⟨6111, 6143, 1024, 22, 5, 1⟩,
   ⟨6143, 6175, 1024, 22, 5, 1⟩, ⟨6175, 6207, 1024, 21, 5, 1⟩, ⟨6207, 6239, 1024, 21, 5, 1⟩,
   ⟨6239, 6271, 1024, 21, 5, 1⟩, ⟨6271, 6303, 1024, 21, 5, 1⟩, ⟨6303, 6335, 1024, 21, 5, 1⟩,
   ⟨6335, 6367, 1024, 21, 5, 1⟩, ⟨6367, 6399, 1024, 21, 5, 1⟩, ⟨6399, 6431, 1024, 21, 5, 1⟩,
   ⟨6431, 6463, 1024, 21, 5, 1⟩, ⟨6463, 6495, 1024, 21, 5, 1⟩, ⟨6495, 6527, 1024, 21, 5, 1⟩,
   ⟨6527, 6559, 1024, 21, 5, 1⟩, ⟨6559, 6591, 1024, 21, 5, 1⟩, ⟨6591, 6623, 1024, 21, 5, 1⟩,
   ⟨6623, 6655, 1024, 21, 5, 1⟩, ⟨6655, 6687, 1024, 21, 5, 1⟩, ⟨6687, 6719, 1024, 21, 5, 1⟩,
   ⟨6719, 6751, 1024, 21, 5, 1⟩, ⟨6751, 6783, 1024, 21, 6, 1⟩, ⟨6783, 6815, 1024, 21, 6, 1⟩,
   ⟨6815, 6847, 1024, 21, 6, 1⟩, ⟨6847, 6879, 1024, 21, 6, 1⟩, ⟨6879, 6911, 1024, 21, 6, 1⟩,
   ⟨6911, 6943, 1024, 21, 6, 1⟩, ⟨6943, 6975, 1024, 21, 6, 1⟩, ⟨6975, 7007, 1024, 21, 6, 1⟩,
   ⟨7007, 7039, 1024, 21, 6, 1⟩, ⟨7039, 7071, 1024, 21, 7, 1⟩, ⟨7071, 7103, 1024, 21, 7, 2⟩,
   ⟨7103, 7119, 1024, 21, 6, 1⟩, ⟨7119, 7135, 1024, 21, 6, 1⟩, ⟨7135, 7151, 1024, 21, 6, 1⟩]
def pcp042_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨7151, 7167, 1024, 21, 6, 1⟩, ⟨7167, 7183, 1024, 21, 6, 1⟩, ⟨7183, 7199, 1024, 21, 6, 1⟩,
   ⟨7199, 7215, 1024, 21, 6, 1⟩, ⟨7215, 7231, 1024, 21, 6, 1⟩, ⟨7231, 7247, 1024, 21, 6, 1⟩,
   ⟨7247, 7263, 1024, 21, 6, 1⟩, ⟨7263, 7279, 1024, 21, 6, 1⟩, ⟨7279, 7295, 1024, 21, 6, 1⟩,
   ⟨7295, 7311, 1024, 21, 6, 1⟩, ⟨7311, 7327, 1024, 21, 6, 1⟩, ⟨7327, 7343, 1024, 21, 6, 1⟩,
   ⟨7343, 7359, 1024, 21, 6, 1⟩, ⟨7359, 7375, 1024, 21, 6, 1⟩, ⟨7375, 7391, 1024, 21, 6, 1⟩,
   ⟨7391, 7407, 1024, 21, 7, 1⟩, ⟨7407, 7423, 1024, 21, 7, 1⟩, ⟨7423, 7439, 1024, 21, 7, 1⟩,
   ⟨7439, 7455, 1024, 21, 7, 1⟩, ⟨7455, 7471, 1024, 21, 7, 1⟩, ⟨7471, 7487, 1024, 21, 7, 1⟩,
   ⟨7487, 7503, 1024, 21, 6, 1⟩, ⟨7503, 7519, 1024, 21, 6, 1⟩, ⟨7519, 7535, 1024, 21, 6, 1⟩,
   ⟨7535, 7551, 1024, 21, 6, 1⟩, ⟨7551, 7567, 1024, 21, 6, 1⟩, ⟨7567, 7583, 1024, 21, 6, 1⟩,
   ⟨7583, 7599, 1024, 21, 6, 1⟩, ⟨7599, 7615, 1024, 21, 6, 1⟩, ⟨7615, 7631, 1024, 21, 6, 1⟩,
   ⟨7631, 7647, 1024, 21, 6, 1⟩, ⟨7647, 7663, 1024, 21, 6, 1⟩, ⟨7663, 7679, 1024, 21, 6, 1⟩,
   ⟨7679, 7695, 1024, 21, 6, 1⟩, ⟨7695, 7711, 1024, 21, 6, 1⟩, ⟨7711, 7727, 1024, 21, 6, 1⟩,
   ⟨7727, 7743, 1024, 21, 6, 1⟩, ⟨7743, 7759, 1024, 21, 6, 1⟩, ⟨7759, 7775, 1024, 21, 6, 1⟩,
   ⟨7775, 7791, 1024, 21, 6, 1⟩, ⟨7791, 7807, 1024, 21, 6, 1⟩, ⟨7807, 7823, 1024, 21, 6, 1⟩,
   ⟨7823, 7839, 1024, 21, 6, 1⟩, ⟨7839, 7855, 1024, 21, 6, 1⟩, ⟨7855, 7871, 1024, 21, 6, 1⟩,
   ⟨7871, 7903, 1024, 21, 7, 2⟩, ⟨7903, 7935, 1024, 21, 7, 2⟩, ⟨7935, 7967, 1024, 21, 6, 2⟩,
   ⟨7967, 7999, 1024, 21, 7, 1⟩, ⟨7999, 8031, 1024, 21, 6, 1⟩, ⟨8031, 8063, 1024, 21, 6, 1⟩,
   ⟨8063, 8095, 1024, 21, 6, 1⟩, ⟨8095, 8127, 1024, 21, 6, 1⟩, ⟨8127, 8159, 1024, 21, 6, 1⟩,
   ⟨8159, 8191, 1024, 21, 6, 1⟩, ⟨8191, 8223, 1024, 21, 6, 1⟩, ⟨8223, 8255, 1024, 20, 6, 1⟩,
   ⟨8255, 8287, 1024, 20, 6, 1⟩, ⟨8287, 8319, 1024, 20, 6, 1⟩, ⟨8319, 8351, 1024, 20, 6, 1⟩]
def pcp042_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨8351, 8383, 1024, 20, 6, 1⟩, ⟨8383, 8415, 1024, 20, 6, 1⟩, ⟨8415, 8447, 1024, 20, 6, 1⟩,
   ⟨8447, 8479, 1024, 20, 6, 1⟩, ⟨8479, 8511, 1024, 20, 6, 1⟩, ⟨8511, 8543, 1024, 20, 6, 1⟩,
   ⟨8543, 8575, 1024, 20, 6, 1⟩, ⟨8575, 8607, 1024, 20, 6, 1⟩, ⟨8607, 8639, 1024, 20, 6, 1⟩,
   ⟨8639, 8671, 1024, 20, 6, 1⟩, ⟨8671, 8703, 1024, 20, 6, 1⟩, ⟨8703, 8735, 1024, 20, 6, 1⟩,
   ⟨8735, 8767, 1024, 20, 6, 1⟩, ⟨8767, 8799, 1024, 20, 6, 1⟩, ⟨8799, 8831, 1024, 20, 6, 1⟩,
   ⟨8831, 8863, 1024, 20, 6, 1⟩, ⟨8863, 8895, 1024, 20, 6, 1⟩, ⟨8895, 8927, 1024, 20, 6, 1⟩,
   ⟨8927, 8959, 1024, 20, 6, 1⟩, ⟨8959, 8991, 1024, 20, 6, 1⟩, ⟨8991, 9023, 1024, 20, 6, 1⟩,
   ⟨9023, 9055, 1024, 20, 6, 1⟩, ⟨9055, 9087, 1024, 20, 6, 1⟩, ⟨9087, 9119, 1024, 20, 6, 1⟩,
   ⟨9119, 9151, 1024, 20, 6, 1⟩, ⟨9151, 9183, 1024, 20, 6, 1⟩, ⟨9183, 9215, 1024, 20, 6, 1⟩,
   ⟨9215, 9247, 1024, 20, 6, 1⟩, ⟨9247, 9279, 1024, 20, 6, 1⟩, ⟨9279, 9311, 1024, 20, 6, 1⟩,
   ⟨9311, 9343, 1024, 20, 6, 1⟩, ⟨9343, 9375, 1024, 20, 6, 1⟩, ⟨9375, 9407, 1024, 20, 6, 1⟩,
   ⟨9407, 9439, 1024, 20, 6, 1⟩, ⟨9439, 9471, 1024, 20, 6, 1⟩, ⟨9471, 9503, 1024, 20, 6, 1⟩,
   ⟨9503, 9535, 1024, 20, 6, 1⟩, ⟨9535, 9567, 1024, 20, 7, 1⟩, ⟨9567, 9599, 1024, 20, 6, 2⟩,
   ⟨9599, 9631, 1024, 20, 6, 2⟩, ⟨9631, 9663, 1024, 20, 7, 2⟩, ⟨9663, 9695, 1024, 20, 7, 2⟩,
   ⟨9695, 9711, 1024, 20, 6, 1⟩, ⟨9711, 9727, 1024, 20, 6, 1⟩, ⟨9727, 9743, 1024, 20, 6, 1⟩,
   ⟨9743, 9759, 1024, 20, 6, 1⟩, ⟨9759, 9775, 1024, 20, 6, 1⟩, ⟨9775, 9791, 1024, 20, 6, 1⟩,
   ⟨9791, 9807, 1024, 20, 6, 1⟩, ⟨9807, 9823, 1024, 20, 6, 1⟩, ⟨9823, 9839, 1024, 20, 6, 1⟩,
   ⟨9839, 9855, 1024, 20, 6, 1⟩, ⟨9855, 9871, 1024, 20, 6, 1⟩, ⟨9871, 9887, 1024, 20, 6, 1⟩,
   ⟨9887, 9903, 1024, 20, 6, 1⟩, ⟨9903, 9919, 1024, 20, 6, 1⟩, ⟨9919, 9935, 1024, 20, 6, 1⟩,
   ⟨9935, 9951, 1024, 20, 6, 1⟩, ⟨9951, 9967, 1024, 20, 6, 1⟩, ⟨9967, 9983, 1024, 20, 6, 1⟩]
def pcp042_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨9983, 9999, 1024, 20, 6, 1⟩, ⟨9999, 10015, 1024, 20, 6, 1⟩, ⟨10015, 10031, 1024, 20, 6, 1⟩,
   ⟨10031, 10047, 1024, 20, 6, 1⟩, ⟨10047, 10063, 1024, 20, 6, 1⟩, ⟨10063, 10079, 1024, 20, 6, 1⟩,
   ⟨10079, 10095, 1024, 20, 6, 1⟩, ⟨10095, 10111, 1024, 20, 6, 1⟩, ⟨10111, 10127, 1024, 20, 6, 1⟩,
   ⟨10127, 10143, 1024, 20, 6, 1⟩, ⟨10143, 10159, 1024, 20, 6, 1⟩, ⟨10159, 10175, 1024, 20, 6, 1⟩,
   ⟨10175, 10191, 1024, 20, 6, 1⟩, ⟨10191, 10207, 1024, 20, 5, 1⟩, ⟨10207, 10223, 1024, 20, 5, 1⟩,
   ⟨10223, 10255, 1024, 20, 7, 2⟩, ⟨10255, 10287, 1024, 19, 6, 2⟩, ⟨10287, 10319, 1024, 19, 7, 1⟩,
   ⟨10319, 10351, 1024, 19, 6, 1⟩, ⟨10351, 10383, 1024, 19, 6, 1⟩, ⟨10383, 10415, 1024, 19, 6, 1⟩,
   ⟨10415, 10447, 1024, 19, 6, 1⟩, ⟨10447, 10479, 1024, 19, 6, 1⟩, ⟨10479, 10511, 1024, 19, 5, 1⟩,
   ⟨10511, 10543, 1024, 19, 5, 1⟩, ⟨10543, 10575, 1024, 19, 5, 1⟩, ⟨10575, 10607, 1024, 19, 5, 1⟩,
   ⟨10607, 10639, 1024, 19, 5, 1⟩, ⟨10639, 10671, 1024, 19, 5, 1⟩, ⟨10671, 10703, 1024, 19, 5, 1⟩,
   ⟨10703, 10735, 1024, 19, 5, 1⟩, ⟨10735, 10767, 1024, 19, 5, 1⟩, ⟨10767, 10799, 1024, 19, 5, 1⟩,
   ⟨10799, 10831, 1024, 19, 5, 1⟩, ⟨10831, 10863, 1024, 19, 5, 1⟩, ⟨10863, 10895, 1024, 19, 5, 1⟩,
   ⟨10895, 10927, 1024, 19, 5, 1⟩, ⟨10927, 10959, 1024, 19, 5, 1⟩, ⟨10959, 11023, 1024, 19, 6, 1⟩,
   ⟨11023, 11087, 1024, 19, 5, 1⟩, ⟨11087, 11151, 1024, 19, 5, 1⟩, ⟨11151, 11215, 1024, 19, 5, 1⟩,
   ⟨11215, 11279, 1024, 19, 5, 1⟩, ⟨11279, 11343, 1024, 19, 5, 1⟩, ⟨11343, 11407, 1024, 19, 5, 1⟩,
   ⟨11407, 11471, 1024, 19, 5, 1⟩, ⟨11471, 11535, 1024, 19, 4, 1⟩, ⟨11535, 11599, 1024, 19, 4, 1⟩,
   ⟨11599, 11663, 1024, 19, 4, 1⟩, ⟨11663, 11727, 1024, 19, 4, 1⟩, ⟨11727, 11791, 1024, 19, 4, 1⟩,
   ⟨11791, 11855, 1024, 19, 4, 1⟩, ⟨11855, 11919, 1024, 19, 4, 1⟩, ⟨11919, 11983, 1024, 19, 4, 1⟩,
   ⟨11983, 12047, 1024, 19, 4, 1⟩, ⟨12047, 12111, 1024, 19, 4, 1⟩, ⟨12111, 12175, 1024, 19, 4, 1⟩,
   ⟨12175, 12303, 1024, 19, 5, 1⟩, ⟨12303, 12431, 1024, 18, 5, 1⟩, ⟨12431, 12559, 1024, 18, 4, 1⟩]
def pcp042_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨12559, 12687, 1024, 18, 4, 1⟩, ⟨12687, 12815, 1024, 18, 4, 1⟩, ⟨12815, 12943, 1024, 18, 4, 1⟩,
   ⟨12943, 13071, 1024, 18, 4, 1⟩, ⟨13071, 13199, 1024, 18, 4, 1⟩, ⟨13199, 13327, 1024, 18, 4, 1⟩,
   ⟨13327, 13455, 1024, 18, 4, 1⟩, ⟨13455, 13583, 1024, 18, 4, 1⟩, ⟨13583, 13711, 1024, 18, 4, 1⟩,
   ⟨13711, 13839, 1024, 18, 4, 1⟩, ⟨13839, 13967, 1024, 18, 4, 1⟩, ⟨13967, 14095, 1024, 18, 4, 1⟩,
   ⟨14095, 14223, 1024, 18, 3, 1⟩, ⟨14223, 14351, 1024, 18, 3, 1⟩, ⟨14351, 14479, 1024, 17, 3, 1⟩,
   ⟨14479, 14735, 1024, 17, 5, 1⟩, ⟨14735, 14991, 1024, 17, 4, 1⟩, ⟨14991, 15247, 1024, 17, 4, 1⟩,
   ⟨15247, 15503, 1024, 17, 4, 1⟩, ⟨15503, 15759, 1024, 17, 4, 1⟩, ⟨15759, 16015, 1024, 17, 4, 1⟩,
   ⟨16015, 16271, 1024, 17, 3, 1⟩, ⟨16271, 16527, 1024, 17, 3, 1⟩, ⟨16527, 16783, 1024, 16, 3, 1⟩,
   ⟨16783, 17039, 1024, 16, 3, 1⟩, ⟨17039, 17295, 1024, 16, 3, 1⟩, ⟨17295, 17551, 1024, 16, 3, 1⟩,
   ⟨17551, 17807, 1024, 16, 3, 1⟩, ⟨17807, 18063, 1024, 16, 3, 1⟩, ⟨18063, 18319, 1024, 16, 3, 1⟩,
   ⟨18319, 18575, 1024, 16, 3, 1⟩, ⟨18575, 18831, 1024, 15, 3, 1⟩, ⟨18831, 19343, 1024, 15, 5, 1⟩,
   ⟨19343, 19855, 1024, 15, 4, 1⟩, ⟨19855, 20367, 1024, 15, 3, 1⟩, ⟨20367, 20879, 1024, 15, 3, 1⟩,
   ⟨20879, 21391, 1024, 14, 3, 1⟩, ⟨21391, 21903, 1024, 14, 3, 1⟩, ⟨21903, 22415, 1024, 14, 3, 1⟩,
   ⟨22415, 22927, 1024, 14, 3, 1⟩, ⟨22927, 23439, 1024, 13, 3, 1⟩, ⟨23439, 23951, 1024, 13, 3, 1⟩,
   ⟨23951, 24463, 1024, 13, 3, 1⟩, ⟨24463, 24975, 1024, 13, 3, 1⟩, ⟨24975, 25487, 1024, 12, 3, 1⟩,
   ⟨25487, 25999, 1024, 12, 3, 1⟩, ⟨25999, 26511, 1024, 12, 3, 1⟩, ⟨26511, 27023, 1024, 12, 3, 1⟩,
   ⟨27023, 27535, 1024, 11, 3, 1⟩, ⟨27535, 28047, 1024, 11, 3, 1⟩, ⟨28047, 29071, 1024, 11, 4, 1⟩,
   ⟨29071, 30095, 1024, 10, 3, 1⟩, ⟨30095, 31119, 1024, 10, 3, 1⟩, ⟨31119, 32143, 1024, 9, 3, 1⟩,
   ⟨32143, 33167, 1024, 9, 3, 1⟩, ⟨33167, 34191, 1024, 8, 3, 1⟩, ⟨34191, 35215, 1024, 8, 3, 1⟩,
   ⟨35215, 36239, 1024, 7, 3, 1⟩, ⟨36239, 37263, 1024, 7, 3, 1⟩, ⟨37263, 38287, 1024, 6, 3, 1⟩]
def pcp042_ev4_s1_boxes_c5 : List EvenFastBox :=
  [⟨38287, 39311, 1024, 6, 3, 1⟩, ⟨39311, 40335, 1024, 5, 3, 1⟩, ⟨40335, 41359, 1024, 5, 3, 1⟩,
   ⟨41359, 42383, 1024, 4, 2, 1⟩, ⟨42383, 43407, 1024, 4, 2, 1⟩, ⟨43407, 44431, 1024, 3, 2, 1⟩,
   ⟨44431, 45455, 1024, 3, 3, 0⟩, ⟨45455, 46479, 1024, 2, 2, 0⟩, ⟨46479, 48527, 1024, 2, 2, 1⟩,
   ⟨48527, 49152, 1024, 1, 1, 0⟩]
def pcp042_ev4_s1_boxes : List EvenFastBox :=
  pcp042_ev4_s1_boxes_c0 ++ pcp042_ev4_s1_boxes_c1 ++ pcp042_ev4_s1_boxes_c2 ++
  pcp042_ev4_s1_boxes_c3 ++ pcp042_ev4_s1_boxes_c4 ++ pcp042_ev4_s1_boxes_c5
private theorem pcp042_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      7151 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      5577 1024 (pcp042_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_59 <|
  hr
private theorem pcp042_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      8351 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      7151 1024 (pcp042_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_119 <|
  hr
private theorem pcp042_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      9983 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      8351 1024 (pcp042_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_179 <|
  hr
private theorem pcp042_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      12559 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      9983 1024 (pcp042_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_239 <|
  hr
private theorem pcp042_ev4_s1_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      38287 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      12559 1024 (pcp042_ev4_s1_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_299 <|
  hr
private theorem pcp042_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      38287 1024 pcp042_ev4_s1_boxes_c5 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp042_ev4_s1_309 <|
  checkEvenSegFast_nil (by decide)
theorem pcp042_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp042_m11 pcp042_m12 pcp042_m22
      pcp042_m11Col pcp042_m12Col pcp042_m22Col
      pcp042_hsI pcp042_hσI pcp042_heI
      4 48 1 49152 1024
      5577 1024 pcp042_ev4_s1_boxes = true :=
  pcp042_ev4_s1_ok_s0 <|
  pcp042_ev4_s1_ok_s1 <|
  pcp042_ev4_s1_ok_s2 <|
  pcp042_ev4_s1_ok_s3 <|
  pcp042_ev4_s1_ok_s4 <|
  pcp042_ev4_s1_ok_last

theorem pcp042_ev4_s1 :
    OnRect 8228 8240 21405 21555 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 4
        5577 1024 49152 1024) :=
  pcp042_evenSeg 4 5577 1024 (by decide) 49152 1024 (by decide)
    pcp042_ev4_s1_boxes rfl pcp042_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
