/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP019Core

/-!
# Parent Even Continuum Chunk 2 for `[1027/2000,103/200]x[517/400,521/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp019_ev4_s0_0 :
    pcp019_evBoxOk 4
      ⟨640, 641, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_1 :
    pcp019_evBoxOk 4
      ⟨641, 643, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_2 :
    pcp019_evBoxOk 4
      ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_3 :
    pcp019_evBoxOk 4
      ⟨647, 651, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_4 :
    pcp019_evBoxOk 4
      ⟨651, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_5 :
    pcp019_evBoxOk 4
      ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_6 :
    pcp019_evBoxOk 4
      ⟨659, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_7 :
    pcp019_evBoxOk 4
      ⟨663, 667, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_8 :
    pcp019_evBoxOk 4
      ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_9 :
    pcp019_evBoxOk 4
      ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_10 :
    pcp019_evBoxOk 4
      ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_11 :
    pcp019_evBoxOk 4
      ⟨673, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_12 :
    pcp019_evBoxOk 4
      ⟨675, 677, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_13 :
    pcp019_evBoxOk 4
      ⟨677, 678, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_14 :
    pcp019_evBoxOk 4
      ⟨678, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_15 :
    pcp019_evBoxOk 4
      ⟨679, 680, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_16 :
    pcp019_evBoxOk 4
      ⟨680, 681, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_17 :
    pcp019_evBoxOk 4
      ⟨681, 682, 128, 22, 9, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_18 :
    pcp019_evBoxOk 4
      ⟨1364, 1365, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s0_19 :
    pcp019_evBoxOk 4
      ⟨5460, 5461, 1024, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp019_ev4_s0_boxes : List EvenFastBox :=
  [⟨640, 641, 128, 22, 7, 2⟩, ⟨641, 643, 128, 22, 5, 1⟩, ⟨643, 647, 128, 22, 6, 1⟩,
   ⟨647, 651, 128, 22, 5, 1⟩, ⟨651, 655, 128, 22, 6, 1⟩, ⟨655, 659, 128, 22, 6, 1⟩,
   ⟨659, 663, 128, 22, 6, 1⟩, ⟨663, 667, 128, 22, 7, 2⟩, ⟨667, 669, 128, 22, 6, 1⟩,
   ⟨669, 671, 128, 22, 6, 1⟩, ⟨671, 673, 128, 22, 6, 1⟩, ⟨673, 675, 128, 22, 7, 1⟩,
   ⟨675, 677, 128, 22, 7, 2⟩, ⟨677, 678, 128, 22, 7, 1⟩, ⟨678, 679, 128, 22, 7, 1⟩,
   ⟨679, 680, 128, 22, 8, 1⟩, ⟨680, 681, 128, 22, 7, 2⟩, ⟨681, 682, 128, 22, 9, 2⟩,
   ⟨1364, 1365, 256, 26, 8, 2⟩, ⟨5460, 5461, 1024, 26, 9, 2⟩]
theorem pcp019_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 5461 1024 640 128 pcp019_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp019_ev4_s0 :
    OnRect 1027 1030 2585 2605 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 4
        640 128 5461 1024) :=
  pcp019_evenSeg 4 640 128 (by decide) 5461 1024 (by decide)
    pcp019_ev4_s0_boxes rfl pcp019_ev4_s0_ok

theorem pcp019_ev4_s1_0 :
    pcp019_evBoxOk 4
      ⟨5557, 5559, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_1 :
    pcp019_evBoxOk 4
      ⟨5559, 5563, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_2 :
    pcp019_evBoxOk 4
      ⟨5563, 5571, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_3 :
    pcp019_evBoxOk 4
      ⟨5571, 5579, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_4 :
    pcp019_evBoxOk 4
      ⟨5579, 5587, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_5 :
    pcp019_evBoxOk 4
      ⟨5587, 5603, 1024, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_6 :
    pcp019_evBoxOk 4
      ⟨5603, 5619, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_7 :
    pcp019_evBoxOk 4
      ⟨5619, 5635, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_8 :
    pcp019_evBoxOk 4
      ⟨5635, 5651, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_9 :
    pcp019_evBoxOk 4
      ⟨5651, 5667, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_10 :
    pcp019_evBoxOk 4
      ⟨5667, 5683, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_11 :
    pcp019_evBoxOk 4
      ⟨5683, 5699, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_12 :
    pcp019_evBoxOk 4
      ⟨5699, 5715, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_13 :
    pcp019_evBoxOk 4
      ⟨5715, 5731, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_14 :
    pcp019_evBoxOk 4
      ⟨5731, 5763, 1024, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_15 :
    pcp019_evBoxOk 4
      ⟨5763, 5795, 1024, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_16 :
    pcp019_evBoxOk 4
      ⟨5795, 5827, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_17 :
    pcp019_evBoxOk 4
      ⟨5827, 5859, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_18 :
    pcp019_evBoxOk 4
      ⟨5859, 5891, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_19 :
    pcp019_evBoxOk 4
      ⟨5891, 5923, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_20 :
    pcp019_evBoxOk 4
      ⟨5923, 5955, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_21 :
    pcp019_evBoxOk 4
      ⟨5955, 5987, 1024, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_22 :
    pcp019_evBoxOk 4
      ⟨5987, 6019, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_23 :
    pcp019_evBoxOk 4
      ⟨6019, 6051, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_24 :
    pcp019_evBoxOk 4
      ⟨6051, 6083, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_25 :
    pcp019_evBoxOk 4
      ⟨6083, 6115, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_26 :
    pcp019_evBoxOk 4
      ⟨6115, 6147, 1024, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_27 :
    pcp019_evBoxOk 4
      ⟨6147, 6179, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_28 :
    pcp019_evBoxOk 4
      ⟨6179, 6211, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_29 :
    pcp019_evBoxOk 4
      ⟨6211, 6243, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_30 :
    pcp019_evBoxOk 4
      ⟨6243, 6275, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_31 :
    pcp019_evBoxOk 4
      ⟨6275, 6307, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_32 :
    pcp019_evBoxOk 4
      ⟨6307, 6339, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_33 :
    pcp019_evBoxOk 4
      ⟨6339, 6371, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_34 :
    pcp019_evBoxOk 4
      ⟨6371, 6403, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_35 :
    pcp019_evBoxOk 4
      ⟨6403, 6435, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_36 :
    pcp019_evBoxOk 4
      ⟨6435, 6467, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_37 :
    pcp019_evBoxOk 4
      ⟨6467, 6499, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_38 :
    pcp019_evBoxOk 4
      ⟨6499, 6531, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_39 :
    pcp019_evBoxOk 4
      ⟨6531, 6563, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_40 :
    pcp019_evBoxOk 4
      ⟨6563, 6595, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_41 :
    pcp019_evBoxOk 4
      ⟨6595, 6627, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_42 :
    pcp019_evBoxOk 4
      ⟨6627, 6659, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_43 :
    pcp019_evBoxOk 4
      ⟨6659, 6691, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_44 :
    pcp019_evBoxOk 4
      ⟨6691, 6723, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_45 :
    pcp019_evBoxOk 4
      ⟨6723, 6755, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_46 :
    pcp019_evBoxOk 4
      ⟨6755, 6787, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_47 :
    pcp019_evBoxOk 4
      ⟨6787, 6819, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_48 :
    pcp019_evBoxOk 4
      ⟨6819, 6851, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_49 :
    pcp019_evBoxOk 4
      ⟨6851, 6883, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_50 :
    pcp019_evBoxOk 4
      ⟨6883, 6915, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_51 :
    pcp019_evBoxOk 4
      ⟨6915, 6947, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_52 :
    pcp019_evBoxOk 4
      ⟨6947, 6979, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_53 :
    pcp019_evBoxOk 4
      ⟨6979, 7011, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_54 :
    pcp019_evBoxOk 4
      ⟨7011, 7043, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_55 :
    pcp019_evBoxOk 4
      ⟨7043, 7075, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_56 :
    pcp019_evBoxOk 4
      ⟨7075, 7107, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_57 :
    pcp019_evBoxOk 4
      ⟨7107, 7139, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_58 :
    pcp019_evBoxOk 4
      ⟨7139, 7171, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_59 :
    pcp019_evBoxOk 4
      ⟨7171, 7203, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_60 :
    pcp019_evBoxOk 4
      ⟨7203, 7235, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_61 :
    pcp019_evBoxOk 4
      ⟨7235, 7267, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_62 :
    pcp019_evBoxOk 4
      ⟨7267, 7299, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_63 :
    pcp019_evBoxOk 4
      ⟨7299, 7331, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_64 :
    pcp019_evBoxOk 4
      ⟨7331, 7363, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_65 :
    pcp019_evBoxOk 4
      ⟨7363, 7395, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_66 :
    pcp019_evBoxOk 4
      ⟨7395, 7427, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_67 :
    pcp019_evBoxOk 4
      ⟨7427, 7459, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_68 :
    pcp019_evBoxOk 4
      ⟨7459, 7491, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_69 :
    pcp019_evBoxOk 4
      ⟨7491, 7523, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_70 :
    pcp019_evBoxOk 4
      ⟨7523, 7555, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_71 :
    pcp019_evBoxOk 4
      ⟨7555, 7587, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_72 :
    pcp019_evBoxOk 4
      ⟨7587, 7619, 1024, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_73 :
    pcp019_evBoxOk 4
      ⟨7619, 7651, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_74 :
    pcp019_evBoxOk 4
      ⟨7651, 7683, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_75 :
    pcp019_evBoxOk 4
      ⟨7683, 7715, 1024, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_76 :
    pcp019_evBoxOk 4
      ⟨7715, 7747, 1024, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_77 :
    pcp019_evBoxOk 4
      ⟨7747, 7779, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_78 :
    pcp019_evBoxOk 4
      ⟨7779, 7811, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_79 :
    pcp019_evBoxOk 4
      ⟨7811, 7843, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_80 :
    pcp019_evBoxOk 4
      ⟨7843, 7875, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_81 :
    pcp019_evBoxOk 4
      ⟨7875, 7907, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_82 :
    pcp019_evBoxOk 4
      ⟨7907, 7939, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_83 :
    pcp019_evBoxOk 4
      ⟨7939, 7971, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_84 :
    pcp019_evBoxOk 4
      ⟨7971, 8003, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_85 :
    pcp019_evBoxOk 4
      ⟨8003, 8035, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_86 :
    pcp019_evBoxOk 4
      ⟨8035, 8067, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_87 :
    pcp019_evBoxOk 4
      ⟨8067, 8099, 1024, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_88 :
    pcp019_evBoxOk 4
      ⟨8099, 8131, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_89 :
    pcp019_evBoxOk 4
      ⟨8131, 8163, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_90 :
    pcp019_evBoxOk 4
      ⟨8163, 8195, 1024, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_91 :
    pcp019_evBoxOk 4
      ⟨8195, 8227, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_92 :
    pcp019_evBoxOk 4
      ⟨8227, 8259, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_93 :
    pcp019_evBoxOk 4
      ⟨8259, 8291, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_94 :
    pcp019_evBoxOk 4
      ⟨8291, 8323, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_95 :
    pcp019_evBoxOk 4
      ⟨8323, 8355, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_96 :
    pcp019_evBoxOk 4
      ⟨8355, 8387, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_97 :
    pcp019_evBoxOk 4
      ⟨8387, 8419, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_98 :
    pcp019_evBoxOk 4
      ⟨8419, 8451, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_99 :
    pcp019_evBoxOk 4
      ⟨8451, 8483, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_100 :
    pcp019_evBoxOk 4
      ⟨8483, 8515, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_101 :
    pcp019_evBoxOk 4
      ⟨8515, 8547, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_102 :
    pcp019_evBoxOk 4
      ⟨8547, 8579, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_103 :
    pcp019_evBoxOk 4
      ⟨8579, 8611, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_104 :
    pcp019_evBoxOk 4
      ⟨8611, 8643, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_105 :
    pcp019_evBoxOk 4
      ⟨8643, 8675, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_106 :
    pcp019_evBoxOk 4
      ⟨8675, 8707, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_107 :
    pcp019_evBoxOk 4
      ⟨8707, 8739, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_108 :
    pcp019_evBoxOk 4
      ⟨8739, 8771, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_109 :
    pcp019_evBoxOk 4
      ⟨8771, 8803, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_110 :
    pcp019_evBoxOk 4
      ⟨8803, 8835, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_111 :
    pcp019_evBoxOk 4
      ⟨8835, 8867, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_112 :
    pcp019_evBoxOk 4
      ⟨8867, 8899, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_113 :
    pcp019_evBoxOk 4
      ⟨8899, 8931, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_114 :
    pcp019_evBoxOk 4
      ⟨8931, 8963, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_115 :
    pcp019_evBoxOk 4
      ⟨8963, 8995, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_116 :
    pcp019_evBoxOk 4
      ⟨8995, 9027, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_117 :
    pcp019_evBoxOk 4
      ⟨9027, 9059, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_118 :
    pcp019_evBoxOk 4
      ⟨9059, 9091, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_119 :
    pcp019_evBoxOk 4
      ⟨9091, 9123, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_120 :
    pcp019_evBoxOk 4
      ⟨9123, 9155, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_121 :
    pcp019_evBoxOk 4
      ⟨9155, 9187, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_122 :
    pcp019_evBoxOk 4
      ⟨9187, 9219, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_123 :
    pcp019_evBoxOk 4
      ⟨9219, 9251, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_124 :
    pcp019_evBoxOk 4
      ⟨9251, 9283, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_125 :
    pcp019_evBoxOk 4
      ⟨9283, 9315, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_126 :
    pcp019_evBoxOk 4
      ⟨9315, 9347, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_127 :
    pcp019_evBoxOk 4
      ⟨9347, 9379, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_128 :
    pcp019_evBoxOk 4
      ⟨9379, 9411, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_129 :
    pcp019_evBoxOk 4
      ⟨9411, 9443, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_130 :
    pcp019_evBoxOk 4
      ⟨9443, 9475, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_131 :
    pcp019_evBoxOk 4
      ⟨9475, 9507, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_132 :
    pcp019_evBoxOk 4
      ⟨9507, 9539, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_133 :
    pcp019_evBoxOk 4
      ⟨9539, 9571, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_134 :
    pcp019_evBoxOk 4
      ⟨9571, 9603, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_135 :
    pcp019_evBoxOk 4
      ⟨9603, 9635, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_136 :
    pcp019_evBoxOk 4
      ⟨9635, 9667, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_137 :
    pcp019_evBoxOk 4
      ⟨9667, 9699, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_138 :
    pcp019_evBoxOk 4
      ⟨9699, 9731, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_139 :
    pcp019_evBoxOk 4
      ⟨9731, 9763, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_140 :
    pcp019_evBoxOk 4
      ⟨9763, 9795, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_141 :
    pcp019_evBoxOk 4
      ⟨9795, 9827, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_142 :
    pcp019_evBoxOk 4
      ⟨9827, 9859, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_143 :
    pcp019_evBoxOk 4
      ⟨9859, 9891, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_144 :
    pcp019_evBoxOk 4
      ⟨9891, 9923, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_145 :
    pcp019_evBoxOk 4
      ⟨9923, 9955, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_146 :
    pcp019_evBoxOk 4
      ⟨9955, 9987, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_147 :
    pcp019_evBoxOk 4
      ⟨9987, 10019, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_148 :
    pcp019_evBoxOk 4
      ⟨10019, 10051, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_149 :
    pcp019_evBoxOk 4
      ⟨10051, 10083, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_150 :
    pcp019_evBoxOk 4
      ⟨10083, 10115, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_151 :
    pcp019_evBoxOk 4
      ⟨10115, 10147, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_152 :
    pcp019_evBoxOk 4
      ⟨10147, 10179, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_153 :
    pcp019_evBoxOk 4
      ⟨10179, 10211, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_154 :
    pcp019_evBoxOk 4
      ⟨10211, 10243, 1024, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_155 :
    pcp019_evBoxOk 4
      ⟨10243, 10275, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_156 :
    pcp019_evBoxOk 4
      ⟨10275, 10307, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_157 :
    pcp019_evBoxOk 4
      ⟨10307, 10339, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_158 :
    pcp019_evBoxOk 4
      ⟨10339, 10371, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_159 :
    pcp019_evBoxOk 4
      ⟨10371, 10403, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_160 :
    pcp019_evBoxOk 4
      ⟨10403, 10435, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_161 :
    pcp019_evBoxOk 4
      ⟨10435, 10467, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_162 :
    pcp019_evBoxOk 4
      ⟨10467, 10499, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_163 :
    pcp019_evBoxOk 4
      ⟨10499, 10531, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_164 :
    pcp019_evBoxOk 4
      ⟨10531, 10563, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_165 :
    pcp019_evBoxOk 4
      ⟨10563, 10627, 1024, 19, 8, 2⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_166 :
    pcp019_evBoxOk 4
      ⟨10627, 10691, 1024, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_167 :
    pcp019_evBoxOk 4
      ⟨10691, 10755, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_168 :
    pcp019_evBoxOk 4
      ⟨10755, 10819, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_169 :
    pcp019_evBoxOk 4
      ⟨10819, 10883, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_170 :
    pcp019_evBoxOk 4
      ⟨10883, 10947, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_171 :
    pcp019_evBoxOk 4
      ⟨10947, 11011, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_172 :
    pcp019_evBoxOk 4
      ⟨11011, 11075, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_173 :
    pcp019_evBoxOk 4
      ⟨11075, 11139, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_174 :
    pcp019_evBoxOk 4
      ⟨11139, 11203, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_175 :
    pcp019_evBoxOk 4
      ⟨11203, 11267, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_176 :
    pcp019_evBoxOk 4
      ⟨11267, 11331, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_177 :
    pcp019_evBoxOk 4
      ⟨11331, 11395, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_178 :
    pcp019_evBoxOk 4
      ⟨11395, 11459, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_179 :
    pcp019_evBoxOk 4
      ⟨11459, 11523, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_180 :
    pcp019_evBoxOk 4
      ⟨11523, 11587, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_181 :
    pcp019_evBoxOk 4
      ⟨11587, 11651, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_182 :
    pcp019_evBoxOk 4
      ⟨11651, 11715, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_183 :
    pcp019_evBoxOk 4
      ⟨11715, 11779, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_184 :
    pcp019_evBoxOk 4
      ⟨11779, 11907, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_185 :
    pcp019_evBoxOk 4
      ⟨11907, 12035, 1024, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_186 :
    pcp019_evBoxOk 4
      ⟨12035, 12163, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_187 :
    pcp019_evBoxOk 4
      ⟨12163, 12291, 1024, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_188 :
    pcp019_evBoxOk 4
      ⟨12291, 12419, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_189 :
    pcp019_evBoxOk 4
      ⟨12419, 12547, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_190 :
    pcp019_evBoxOk 4
      ⟨12547, 12675, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_191 :
    pcp019_evBoxOk 4
      ⟨12675, 12803, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_192 :
    pcp019_evBoxOk 4
      ⟨12803, 12931, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_193 :
    pcp019_evBoxOk 4
      ⟨12931, 13059, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_194 :
    pcp019_evBoxOk 4
      ⟨13059, 13187, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_195 :
    pcp019_evBoxOk 4
      ⟨13187, 13315, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_196 :
    pcp019_evBoxOk 4
      ⟨13315, 13443, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_197 :
    pcp019_evBoxOk 4
      ⟨13443, 13571, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_198 :
    pcp019_evBoxOk 4
      ⟨13571, 13699, 1024, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_199 :
    pcp019_evBoxOk 4
      ⟨13699, 13827, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_200 :
    pcp019_evBoxOk 4
      ⟨13827, 13955, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_201 :
    pcp019_evBoxOk 4
      ⟨13955, 14083, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_202 :
    pcp019_evBoxOk 4
      ⟨14083, 14211, 1024, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_203 :
    pcp019_evBoxOk 4
      ⟨14211, 14467, 1024, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_204 :
    pcp019_evBoxOk 4
      ⟨14467, 14723, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_205 :
    pcp019_evBoxOk 4
      ⟨14723, 14979, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_206 :
    pcp019_evBoxOk 4
      ⟨14979, 15235, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_207 :
    pcp019_evBoxOk 4
      ⟨15235, 15491, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_208 :
    pcp019_evBoxOk 4
      ⟨15491, 15747, 1024, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_209 :
    pcp019_evBoxOk 4
      ⟨15747, 16003, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_210 :
    pcp019_evBoxOk 4
      ⟨16003, 16259, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_211 :
    pcp019_evBoxOk 4
      ⟨16259, 16515, 1024, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_212 :
    pcp019_evBoxOk 4
      ⟨16515, 16771, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_213 :
    pcp019_evBoxOk 4
      ⟨16771, 17027, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_214 :
    pcp019_evBoxOk 4
      ⟨17027, 17283, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_215 :
    pcp019_evBoxOk 4
      ⟨17283, 17539, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_216 :
    pcp019_evBoxOk 4
      ⟨17539, 17795, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_217 :
    pcp019_evBoxOk 4
      ⟨17795, 18051, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_218 :
    pcp019_evBoxOk 4
      ⟨18051, 18307, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_219 :
    pcp019_evBoxOk 4
      ⟨18307, 18563, 1024, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_220 :
    pcp019_evBoxOk 4
      ⟨18563, 18819, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_221 :
    pcp019_evBoxOk 4
      ⟨18819, 19075, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_222 :
    pcp019_evBoxOk 4
      ⟨19075, 19587, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_223 :
    pcp019_evBoxOk 4
      ⟨19587, 20099, 1024, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_224 :
    pcp019_evBoxOk 4
      ⟨20099, 20611, 1024, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_225 :
    pcp019_evBoxOk 4
      ⟨20611, 21123, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_226 :
    pcp019_evBoxOk 4
      ⟨21123, 21635, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_227 :
    pcp019_evBoxOk 4
      ⟨21635, 22147, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_228 :
    pcp019_evBoxOk 4
      ⟨22147, 22659, 1024, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_229 :
    pcp019_evBoxOk 4
      ⟨22659, 23171, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_230 :
    pcp019_evBoxOk 4
      ⟨23171, 23683, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_231 :
    pcp019_evBoxOk 4
      ⟨23683, 24195, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_232 :
    pcp019_evBoxOk 4
      ⟨24195, 24707, 1024, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_233 :
    pcp019_evBoxOk 4
      ⟨24707, 25219, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_234 :
    pcp019_evBoxOk 4
      ⟨25219, 25731, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_235 :
    pcp019_evBoxOk 4
      ⟨25731, 26243, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_236 :
    pcp019_evBoxOk 4
      ⟨26243, 26755, 1024, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_237 :
    pcp019_evBoxOk 4
      ⟨26755, 27267, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_238 :
    pcp019_evBoxOk 4
      ⟨27267, 27779, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_239 :
    pcp019_evBoxOk 4
      ⟨27779, 28291, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_240 :
    pcp019_evBoxOk 4
      ⟨28291, 28803, 1024, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_241 :
    pcp019_evBoxOk 4
      ⟨28803, 29315, 1024, 10, 2, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_242 :
    pcp019_evBoxOk 4
      ⟨29315, 30339, 1024, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_243 :
    pcp019_evBoxOk 4
      ⟨30339, 31363, 1024, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_244 :
    pcp019_evBoxOk 4
      ⟨31363, 32387, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_245 :
    pcp019_evBoxOk 4
      ⟨32387, 33411, 1024, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_246 :
    pcp019_evBoxOk 4
      ⟨33411, 34435, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_247 :
    pcp019_evBoxOk 4
      ⟨34435, 35459, 1024, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_248 :
    pcp019_evBoxOk 4
      ⟨35459, 36483, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_249 :
    pcp019_evBoxOk 4
      ⟨36483, 37507, 1024, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_250 :
    pcp019_evBoxOk 4
      ⟨37507, 38531, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_251 :
    pcp019_evBoxOk 4
      ⟨38531, 39555, 1024, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_252 :
    pcp019_evBoxOk 4
      ⟨39555, 40579, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_253 :
    pcp019_evBoxOk 4
      ⟨40579, 41603, 1024, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_254 :
    pcp019_evBoxOk 4
      ⟨41603, 42627, 1024, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_255 :
    pcp019_evBoxOk 4
      ⟨42627, 43651, 1024, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_256 :
    pcp019_evBoxOk 4
      ⟨43651, 44675, 1024, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_257 :
    pcp019_evBoxOk 4
      ⟨44675, 45699, 1024, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_258 :
    pcp019_evBoxOk 4
      ⟨45699, 46723, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_259 :
    pcp019_evBoxOk 4
      ⟨46723, 47747, 1024, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp019_ev4_s1_260 :
    pcp019_evBoxOk 4
      ⟨47747, 49152, 1024, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp019_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨5557, 5559, 1024, 26, 7, 1⟩, ⟨5559, 5563, 1024, 26, 8, 1⟩, ⟨5563, 5571, 1024, 22, 7, 2⟩,
   ⟨5571, 5579, 1024, 22, 7, 2⟩, ⟨5579, 5587, 1024, 22, 7, 1⟩, ⟨5587, 5603, 1024, 22, 8, 2⟩,
   ⟨5603, 5619, 1024, 22, 7, 2⟩, ⟨5619, 5635, 1024, 22, 7, 1⟩, ⟨5635, 5651, 1024, 22, 7, 1⟩,
   ⟨5651, 5667, 1024, 22, 6, 1⟩, ⟨5667, 5683, 1024, 22, 6, 1⟩, ⟨5683, 5699, 1024, 22, 6, 1⟩,
   ⟨5699, 5715, 1024, 22, 6, 1⟩, ⟨5715, 5731, 1024, 22, 6, 1⟩, ⟨5731, 5763, 1024, 22, 7, 2⟩,
   ⟨5763, 5795, 1024, 22, 7, 1⟩, ⟨5795, 5827, 1024, 22, 6, 1⟩, ⟨5827, 5859, 1024, 22, 6, 1⟩,
   ⟨5859, 5891, 1024, 22, 6, 1⟩, ⟨5891, 5923, 1024, 22, 6, 1⟩, ⟨5923, 5955, 1024, 22, 6, 1⟩,
   ⟨5955, 5987, 1024, 22, 6, 1⟩, ⟨5987, 6019, 1024, 22, 5, 1⟩, ⟨6019, 6051, 1024, 22, 5, 1⟩,
   ⟨6051, 6083, 1024, 22, 5, 1⟩, ⟨6083, 6115, 1024, 22, 5, 1⟩, ⟨6115, 6147, 1024, 22, 5, 1⟩,
   ⟨6147, 6179, 1024, 21, 5, 1⟩, ⟨6179, 6211, 1024, 21, 5, 1⟩, ⟨6211, 6243, 1024, 21, 5, 1⟩,
   ⟨6243, 6275, 1024, 21, 5, 1⟩, ⟨6275, 6307, 1024, 21, 5, 1⟩, ⟨6307, 6339, 1024, 21, 5, 1⟩,
   ⟨6339, 6371, 1024, 21, 5, 1⟩, ⟨6371, 6403, 1024, 21, 5, 1⟩, ⟨6403, 6435, 1024, 21, 5, 1⟩,
   ⟨6435, 6467, 1024, 21, 5, 1⟩, ⟨6467, 6499, 1024, 21, 5, 1⟩, ⟨6499, 6531, 1024, 21, 5, 1⟩,
   ⟨6531, 6563, 1024, 21, 5, 1⟩, ⟨6563, 6595, 1024, 21, 5, 1⟩, ⟨6595, 6627, 1024, 21, 5, 1⟩,
   ⟨6627, 6659, 1024, 21, 5, 1⟩, ⟨6659, 6691, 1024, 21, 5, 1⟩, ⟨6691, 6723, 1024, 21, 5, 1⟩,
   ⟨6723, 6755, 1024, 21, 5, 1⟩, ⟨6755, 6787, 1024, 21, 5, 1⟩, ⟨6787, 6819, 1024, 21, 5, 1⟩,
   ⟨6819, 6851, 1024, 21, 5, 1⟩, ⟨6851, 6883, 1024, 21, 5, 1⟩, ⟨6883, 6915, 1024, 21, 5, 1⟩,
   ⟨6915, 6947, 1024, 21, 5, 1⟩, ⟨6947, 6979, 1024, 21, 6, 1⟩, ⟨6979, 7011, 1024, 21, 6, 1⟩,
   ⟨7011, 7043, 1024, 21, 6, 1⟩, ⟨7043, 7075, 1024, 21, 6, 1⟩, ⟨7075, 7107, 1024, 21, 6, 1⟩,
   ⟨7107, 7139, 1024, 21, 6, 1⟩, ⟨7139, 7171, 1024, 21, 6, 1⟩, ⟨7171, 7203, 1024, 21, 6, 1⟩]
def pcp019_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨7203, 7235, 1024, 21, 6, 1⟩, ⟨7235, 7267, 1024, 21, 6, 1⟩, ⟨7267, 7299, 1024, 21, 6, 1⟩,
   ⟨7299, 7331, 1024, 21, 7, 1⟩, ⟨7331, 7363, 1024, 21, 7, 1⟩, ⟨7363, 7395, 1024, 21, 6, 2⟩,
   ⟨7395, 7427, 1024, 21, 7, 2⟩, ⟨7427, 7459, 1024, 21, 7, 2⟩, ⟨7459, 7491, 1024, 21, 7, 2⟩,
   ⟨7491, 7523, 1024, 21, 7, 2⟩, ⟨7523, 7555, 1024, 21, 7, 2⟩, ⟨7555, 7587, 1024, 21, 7, 2⟩,
   ⟨7587, 7619, 1024, 21, 7, 2⟩, ⟨7619, 7651, 1024, 21, 6, 2⟩, ⟨7651, 7683, 1024, 21, 6, 2⟩,
   ⟨7683, 7715, 1024, 21, 6, 2⟩, ⟨7715, 7747, 1024, 21, 7, 1⟩, ⟨7747, 7779, 1024, 21, 6, 1⟩,
   ⟨7779, 7811, 1024, 21, 6, 1⟩, ⟨7811, 7843, 1024, 21, 6, 1⟩, ⟨7843, 7875, 1024, 21, 6, 1⟩,
   ⟨7875, 7907, 1024, 21, 6, 1⟩, ⟨7907, 7939, 1024, 21, 6, 1⟩, ⟨7939, 7971, 1024, 21, 6, 1⟩,
   ⟨7971, 8003, 1024, 21, 6, 1⟩, ⟨8003, 8035, 1024, 21, 6, 1⟩, ⟨8035, 8067, 1024, 21, 6, 1⟩,
   ⟨8067, 8099, 1024, 21, 6, 1⟩, ⟨8099, 8131, 1024, 21, 5, 1⟩, ⟨8131, 8163, 1024, 21, 5, 1⟩,
   ⟨8163, 8195, 1024, 21, 5, 1⟩, ⟨8195, 8227, 1024, 20, 5, 1⟩, ⟨8227, 8259, 1024, 20, 5, 1⟩,
   ⟨8259, 8291, 1024, 20, 5, 1⟩, ⟨8291, 8323, 1024, 20, 5, 1⟩, ⟨8323, 8355, 1024, 20, 5, 1⟩,
   ⟨8355, 8387, 1024, 20, 5, 1⟩, ⟨8387, 8419, 1024, 20, 5, 1⟩, ⟨8419, 8451, 1024, 20, 5, 1⟩,
   ⟨8451, 8483, 1024, 20, 5, 1⟩, ⟨8483, 8515, 1024, 20, 5, 1⟩, ⟨8515, 8547, 1024, 20, 5, 1⟩,
   ⟨8547, 8579, 1024, 20, 5, 1⟩, ⟨8579, 8611, 1024, 20, 5, 1⟩, ⟨8611, 8643, 1024, 20, 5, 1⟩,
   ⟨8643, 8675, 1024, 20, 5, 1⟩, ⟨8675, 8707, 1024, 20, 5, 1⟩, ⟨8707, 8739, 1024, 20, 5, 1⟩,
   ⟨8739, 8771, 1024, 20, 5, 1⟩, ⟨8771, 8803, 1024, 20, 5, 1⟩, ⟨8803, 8835, 1024, 20, 5, 1⟩,
   ⟨8835, 8867, 1024, 20, 5, 1⟩, ⟨8867, 8899, 1024, 20, 5, 1⟩, ⟨8899, 8931, 1024, 20, 5, 1⟩,
   ⟨8931, 8963, 1024, 20, 5, 1⟩, ⟨8963, 8995, 1024, 20, 5, 1⟩, ⟨8995, 9027, 1024, 20, 5, 1⟩,
   ⟨9027, 9059, 1024, 20, 5, 1⟩, ⟨9059, 9091, 1024, 20, 5, 1⟩, ⟨9091, 9123, 1024, 20, 5, 1⟩]
def pcp019_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨9123, 9155, 1024, 20, 5, 1⟩, ⟨9155, 9187, 1024, 20, 5, 1⟩, ⟨9187, 9219, 1024, 20, 5, 1⟩,
   ⟨9219, 9251, 1024, 20, 5, 1⟩, ⟨9251, 9283, 1024, 20, 5, 1⟩, ⟨9283, 9315, 1024, 20, 5, 1⟩,
   ⟨9315, 9347, 1024, 20, 5, 1⟩, ⟨9347, 9379, 1024, 20, 5, 1⟩, ⟨9379, 9411, 1024, 20, 5, 1⟩,
   ⟨9411, 9443, 1024, 20, 5, 1⟩, ⟨9443, 9475, 1024, 20, 5, 1⟩, ⟨9475, 9507, 1024, 20, 5, 1⟩,
   ⟨9507, 9539, 1024, 20, 5, 1⟩, ⟨9539, 9571, 1024, 20, 5, 1⟩, ⟨9571, 9603, 1024, 20, 5, 1⟩,
   ⟨9603, 9635, 1024, 20, 5, 1⟩, ⟨9635, 9667, 1024, 20, 5, 1⟩, ⟨9667, 9699, 1024, 20, 5, 1⟩,
   ⟨9699, 9731, 1024, 20, 5, 1⟩, ⟨9731, 9763, 1024, 20, 5, 1⟩, ⟨9763, 9795, 1024, 20, 5, 1⟩,
   ⟨9795, 9827, 1024, 20, 5, 1⟩, ⟨9827, 9859, 1024, 20, 5, 1⟩, ⟨9859, 9891, 1024, 20, 5, 1⟩,
   ⟨9891, 9923, 1024, 20, 5, 1⟩, ⟨9923, 9955, 1024, 20, 5, 1⟩, ⟨9955, 9987, 1024, 20, 5, 1⟩,
   ⟨9987, 10019, 1024, 20, 5, 1⟩, ⟨10019, 10051, 1024, 20, 5, 1⟩, ⟨10051, 10083, 1024, 20, 5, 1⟩,
   ⟨10083, 10115, 1024, 20, 5, 1⟩, ⟨10115, 10147, 1024, 20, 5, 1⟩, ⟨10147, 10179, 1024, 20, 5, 1⟩,
   ⟨10179, 10211, 1024, 20, 5, 1⟩, ⟨10211, 10243, 1024, 20, 5, 1⟩, ⟨10243, 10275, 1024, 19, 5, 1⟩,
   ⟨10275, 10307, 1024, 19, 5, 1⟩, ⟨10307, 10339, 1024, 19, 5, 1⟩, ⟨10339, 10371, 1024, 19, 5, 1⟩,
   ⟨10371, 10403, 1024, 19, 5, 1⟩, ⟨10403, 10435, 1024, 19, 5, 1⟩, ⟨10435, 10467, 1024, 19, 5, 1⟩,
   ⟨10467, 10499, 1024, 19, 5, 1⟩, ⟨10499, 10531, 1024, 19, 5, 1⟩, ⟨10531, 10563, 1024, 19, 5, 1⟩,
   ⟨10563, 10627, 1024, 19, 8, 2⟩, ⟨10627, 10691, 1024, 19, 6, 1⟩, ⟨10691, 10755, 1024, 19, 5, 1⟩,
   ⟨10755, 10819, 1024, 19, 5, 1⟩, ⟨10819, 10883, 1024, 19, 5, 1⟩, ⟨10883, 10947, 1024, 19, 5, 1⟩,
   ⟨10947, 11011, 1024, 19, 5, 1⟩, ⟨11011, 11075, 1024, 19, 5, 1⟩, ⟨11075, 11139, 1024, 19, 5, 1⟩,
   ⟨11139, 11203, 1024, 19, 4, 1⟩, ⟨11203, 11267, 1024, 19, 4, 1⟩, ⟨11267, 11331, 1024, 19, 4, 1⟩,
   ⟨11331, 11395, 1024, 19, 4, 1⟩, ⟨11395, 11459, 1024, 19, 4, 1⟩, ⟨11459, 11523, 1024, 19, 4, 1⟩]
def pcp019_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨11523, 11587, 1024, 19, 4, 1⟩, ⟨11587, 11651, 1024, 19, 4, 1⟩, ⟨11651, 11715, 1024, 19, 4, 1⟩,
   ⟨11715, 11779, 1024, 19, 4, 1⟩, ⟨11779, 11907, 1024, 19, 5, 1⟩, ⟨11907, 12035, 1024, 19, 5, 1⟩,
   ⟨12035, 12163, 1024, 19, 4, 1⟩, ⟨12163, 12291, 1024, 19, 4, 1⟩, ⟨12291, 12419, 1024, 18, 4, 1⟩,
   ⟨12419, 12547, 1024, 18, 4, 1⟩, ⟨12547, 12675, 1024, 18, 4, 1⟩, ⟨12675, 12803, 1024, 18, 4, 1⟩,
   ⟨12803, 12931, 1024, 18, 4, 1⟩, ⟨12931, 13059, 1024, 18, 4, 1⟩, ⟨13059, 13187, 1024, 18, 4, 1⟩,
   ⟨13187, 13315, 1024, 18, 4, 1⟩, ⟨13315, 13443, 1024, 18, 4, 1⟩, ⟨13443, 13571, 1024, 18, 4, 1⟩,
   ⟨13571, 13699, 1024, 18, 4, 1⟩, ⟨13699, 13827, 1024, 18, 3, 1⟩, ⟨13827, 13955, 1024, 18, 3, 1⟩,
   ⟨13955, 14083, 1024, 18, 3, 1⟩, ⟨14083, 14211, 1024, 18, 3, 1⟩, ⟨14211, 14467, 1024, 18, 5, 1⟩,
   ⟨14467, 14723, 1024, 17, 4, 1⟩, ⟨14723, 14979, 1024, 17, 4, 1⟩, ⟨14979, 15235, 1024, 17, 4, 1⟩,
   ⟨15235, 15491, 1024, 17, 4, 1⟩, ⟨15491, 15747, 1024, 17, 4, 1⟩, ⟨15747, 16003, 1024, 17, 3, 1⟩,
   ⟨16003, 16259, 1024, 17, 3, 1⟩, ⟨16259, 16515, 1024, 17, 3, 1⟩, ⟨16515, 16771, 1024, 16, 3, 1⟩,
   ⟨16771, 17027, 1024, 16, 3, 1⟩, ⟨17027, 17283, 1024, 16, 3, 1⟩, ⟨17283, 17539, 1024, 16, 3, 1⟩,
   ⟨17539, 17795, 1024, 16, 3, 1⟩, ⟨17795, 18051, 1024, 16, 3, 1⟩, ⟨18051, 18307, 1024, 16, 3, 1⟩,
   ⟨18307, 18563, 1024, 16, 3, 1⟩, ⟨18563, 18819, 1024, 15, 3, 1⟩, ⟨18819, 19075, 1024, 15, 3, 1⟩,
   ⟨19075, 19587, 1024, 15, 4, 1⟩, ⟨19587, 20099, 1024, 15, 4, 1⟩, ⟨20099, 20611, 1024, 15, 3, 1⟩,
   ⟨20611, 21123, 1024, 14, 3, 1⟩, ⟨21123, 21635, 1024, 14, 3, 1⟩, ⟨21635, 22147, 1024, 14, 3, 1⟩,
   ⟨22147, 22659, 1024, 14, 3, 1⟩, ⟨22659, 23171, 1024, 13, 3, 1⟩, ⟨23171, 23683, 1024, 13, 3, 1⟩,
   ⟨23683, 24195, 1024, 13, 3, 1⟩, ⟨24195, 24707, 1024, 13, 3, 1⟩, ⟨24707, 25219, 1024, 12, 3, 1⟩,
   ⟨25219, 25731, 1024, 12, 3, 1⟩, ⟨25731, 26243, 1024, 12, 3, 1⟩, ⟨26243, 26755, 1024, 12, 3, 1⟩,
   ⟨26755, 27267, 1024, 11, 3, 1⟩, ⟨27267, 27779, 1024, 11, 3, 1⟩, ⟨27779, 28291, 1024, 11, 3, 1⟩]
def pcp019_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨28291, 28803, 1024, 11, 3, 1⟩, ⟨28803, 29315, 1024, 10, 2, 1⟩, ⟨29315, 30339, 1024, 10, 4, 1⟩,
   ⟨30339, 31363, 1024, 10, 3, 1⟩, ⟨31363, 32387, 1024, 9, 3, 1⟩, ⟨32387, 33411, 1024, 9, 3, 1⟩,
   ⟨33411, 34435, 1024, 8, 3, 1⟩, ⟨34435, 35459, 1024, 8, 3, 1⟩, ⟨35459, 36483, 1024, 7, 3, 1⟩,
   ⟨36483, 37507, 1024, 7, 3, 1⟩, ⟨37507, 38531, 1024, 6, 3, 1⟩, ⟨38531, 39555, 1024, 6, 3, 1⟩,
   ⟨39555, 40579, 1024, 5, 3, 1⟩, ⟨40579, 41603, 1024, 5, 3, 1⟩, ⟨41603, 42627, 1024, 4, 3, 1⟩,
   ⟨42627, 43651, 1024, 4, 2, 1⟩, ⟨43651, 44675, 1024, 3, 2, 1⟩, ⟨44675, 45699, 1024, 3, 2, 1⟩,
   ⟨45699, 46723, 1024, 2, 2, 0⟩, ⟨46723, 47747, 1024, 2, 2, 0⟩, ⟨47747, 49152, 1024, 1, 1, 1⟩]
def pcp019_ev4_s1_boxes : List EvenFastBox :=
  pcp019_ev4_s1_boxes_c0 ++ pcp019_ev4_s1_boxes_c1 ++ pcp019_ev4_s1_boxes_c2 ++
  pcp019_ev4_s1_boxes_c3 ++ pcp019_ev4_s1_boxes_c4
private theorem pcp019_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      7203 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      5557 1024 (pcp019_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_59 <|
  hr
private theorem pcp019_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      9123 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      7203 1024 (pcp019_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_119 <|
  hr
private theorem pcp019_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      11523 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      9123 1024 (pcp019_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_179 <|
  hr
private theorem pcp019_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      28291 1024 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      11523 1024 (pcp019_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_239 <|
  hr
private theorem pcp019_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      28291 1024 pcp019_ev4_s1_boxes_c4 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp019_ev4_s1_260 <|
  checkEvenSegFast_nil (by decide)
theorem pcp019_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp019_m11 pcp019_m12 pcp019_m22
      pcp019_m11Col pcp019_m12Col pcp019_m22Col
      pcp019_hsI pcp019_hσI pcp019_heI
      4 48 1 49152 1024
      5557 1024 pcp019_ev4_s1_boxes = true :=
  pcp019_ev4_s1_ok_s0 <|
  pcp019_ev4_s1_ok_s1 <|
  pcp019_ev4_s1_ok_s2 <|
  pcp019_ev4_s1_ok_s3 <|
  pcp019_ev4_s1_ok_last

theorem pcp019_ev4_s1 :
    OnRect 1027 1030 2585 2605 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 4
        5557 1024 49152 1024) :=
  pcp019_evenSeg 4 5557 1024 (by decide) 49152 1024 (by decide)
    pcp019_ev4_s1_boxes rfl pcp019_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
