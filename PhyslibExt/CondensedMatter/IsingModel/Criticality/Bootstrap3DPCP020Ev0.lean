/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Even Continuum Chunk 0 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_ev0_s0_0 :
    pcp020_evBoxOk 0
      ⟨193, 195, 64, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_1 :
    pcp020_evBoxOk 0
      ⟨195, 197, 64, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_2 :
    pcp020_evBoxOk 0
      ⟨197, 201, 64, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_3 :
    pcp020_evBoxOk 0
      ⟨201, 205, 64, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_4 :
    pcp020_evBoxOk 0
      ⟨205, 207, 64, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_5 :
    pcp020_evBoxOk 0
      ⟨207, 209, 64, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_6 :
    pcp020_evBoxOk 0
      ⟨209, 211, 64, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_7 :
    pcp020_evBoxOk 0
      ⟨211, 213, 64, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_8 :
    pcp020_evBoxOk 0
      ⟨213, 215, 64, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_9 :
    pcp020_evBoxOk 0
      ⟨215, 217, 64, 23, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_10 :
    pcp020_evBoxOk 0
      ⟨217, 218, 64, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_11 :
    pcp020_evBoxOk 0
      ⟨218, 219, 64, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_12 :
    pcp020_evBoxOk 0
      ⟨219, 220, 64, 23, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_13 :
    pcp020_evBoxOk 0
      ⟨220, 221, 64, 23, 9, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_14 :
    pcp020_evBoxOk 0
      ⟨442, 443, 128, 23, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_15 :
    pcp020_evBoxOk 0
      ⟨886, 887, 256, 27, 9, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_16 :
    pcp020_evBoxOk 0
      ⟨887, 888, 256, 27, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s0_17 :
    pcp020_evBoxOk 0
      ⟨1776, 1777, 512, 27, 10, 2⟩ = true := by
  decide +kernel
def pcp020_ev0_s0_boxes : List EvenFastBox :=
  [⟨193, 195, 64, 23, 6, 1⟩, ⟨195, 197, 64, 23, 6, 1⟩, ⟨197, 201, 64, 23, 7, 1⟩,
   ⟨201, 205, 64, 23, 7, 1⟩, ⟨205, 207, 64, 23, 6, 1⟩, ⟨207, 209, 64, 23, 6, 1⟩,
   ⟨209, 211, 64, 23, 6, 1⟩, ⟨211, 213, 64, 23, 6, 1⟩, ⟨213, 215, 64, 23, 7, 1⟩,
   ⟨215, 217, 64, 23, 8, 1⟩, ⟨217, 218, 64, 23, 7, 1⟩, ⟨218, 219, 64, 23, 7, 1⟩,
   ⟨219, 220, 64, 23, 8, 1⟩, ⟨220, 221, 64, 23, 9, 2⟩, ⟨442, 443, 128, 23, 8, 2⟩,
   ⟨886, 887, 256, 27, 9, 1⟩, ⟨887, 888, 256, 27, 8, 2⟩, ⟨1776, 1777, 512, 27, 10, 2⟩]
theorem pcp020_ev0_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 1777 512 193 64 pcp020_ev0_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp020_ev0_s0 :
    OnRect 515 517 1270 1280 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 0
        193 64 1777 512) :=
  pcp020_evenSeg 0 193 64 (by decide) 1777 512 (by decide)
    pcp020_ev0_s0_boxes rfl pcp020_ev0_s0_ok

theorem pcp020_ev0_s1_0 :
    pcp020_evBoxOk 0
      ⟨1801, 1803, 512, 27, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_1 :
    pcp020_evBoxOk 0
      ⟨1803, 1807, 512, 23, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_2 :
    pcp020_evBoxOk 0
      ⟨1807, 1815, 512, 23, 8, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_3 :
    pcp020_evBoxOk 0
      ⟨1815, 1823, 512, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_4 :
    pcp020_evBoxOk 0
      ⟨1823, 1831, 512, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_5 :
    pcp020_evBoxOk 0
      ⟨1831, 1839, 512, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_6 :
    pcp020_evBoxOk 0
      ⟨1839, 1855, 512, 23, 8, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_7 :
    pcp020_evBoxOk 0
      ⟨1855, 1871, 512, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_8 :
    pcp020_evBoxOk 0
      ⟨1871, 1887, 512, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_9 :
    pcp020_evBoxOk 0
      ⟨1887, 1903, 512, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_10 :
    pcp020_evBoxOk 0
      ⟨1903, 1919, 512, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_11 :
    pcp020_evBoxOk 0
      ⟨1919, 1935, 512, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_12 :
    pcp020_evBoxOk 0
      ⟨1935, 1967, 512, 23, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_13 :
    pcp020_evBoxOk 0
      ⟨1967, 1999, 512, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_14 :
    pcp020_evBoxOk 0
      ⟨1999, 2031, 512, 23, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_15 :
    pcp020_evBoxOk 0
      ⟨2031, 2063, 512, 23, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_16 :
    pcp020_evBoxOk 0
      ⟨2063, 2095, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_17 :
    pcp020_evBoxOk 0
      ⟨2095, 2127, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_18 :
    pcp020_evBoxOk 0
      ⟨2127, 2159, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_19 :
    pcp020_evBoxOk 0
      ⟨2159, 2191, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_20 :
    pcp020_evBoxOk 0
      ⟨2191, 2223, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_21 :
    pcp020_evBoxOk 0
      ⟨2223, 2255, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_22 :
    pcp020_evBoxOk 0
      ⟨2255, 2287, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_23 :
    pcp020_evBoxOk 0
      ⟨2287, 2319, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_24 :
    pcp020_evBoxOk 0
      ⟨2319, 2351, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_25 :
    pcp020_evBoxOk 0
      ⟨2351, 2383, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_26 :
    pcp020_evBoxOk 0
      ⟨2383, 2415, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_27 :
    pcp020_evBoxOk 0
      ⟨2415, 2447, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_28 :
    pcp020_evBoxOk 0
      ⟨2447, 2479, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_29 :
    pcp020_evBoxOk 0
      ⟨2479, 2511, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_30 :
    pcp020_evBoxOk 0
      ⟨2511, 2575, 512, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_31 :
    pcp020_evBoxOk 0
      ⟨2575, 2639, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_32 :
    pcp020_evBoxOk 0
      ⟨2639, 2703, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_33 :
    pcp020_evBoxOk 0
      ⟨2703, 2767, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_34 :
    pcp020_evBoxOk 0
      ⟨2767, 2831, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_35 :
    pcp020_evBoxOk 0
      ⟨2831, 2895, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_36 :
    pcp020_evBoxOk 0
      ⟨2895, 2959, 512, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_37 :
    pcp020_evBoxOk 0
      ⟨2959, 3023, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_38 :
    pcp020_evBoxOk 0
      ⟨3023, 3087, 512, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_39 :
    pcp020_evBoxOk 0
      ⟨3087, 3151, 512, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_40 :
    pcp020_evBoxOk 0
      ⟨3151, 3215, 512, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_41 :
    pcp020_evBoxOk 0
      ⟨3215, 3247, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_42 :
    pcp020_evBoxOk 0
      ⟨3247, 3279, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_43 :
    pcp020_evBoxOk 0
      ⟨3279, 3311, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_44 :
    pcp020_evBoxOk 0
      ⟨3311, 3343, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_45 :
    pcp020_evBoxOk 0
      ⟨3343, 3375, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_46 :
    pcp020_evBoxOk 0
      ⟨3375, 3407, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_47 :
    pcp020_evBoxOk 0
      ⟨3407, 3439, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_48 :
    pcp020_evBoxOk 0
      ⟨3439, 3471, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_49 :
    pcp020_evBoxOk 0
      ⟨3471, 3503, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_50 :
    pcp020_evBoxOk 0
      ⟨3503, 3535, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_51 :
    pcp020_evBoxOk 0
      ⟨3535, 3567, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_52 :
    pcp020_evBoxOk 0
      ⟨3567, 3599, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_53 :
    pcp020_evBoxOk 0
      ⟨3599, 3631, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_54 :
    pcp020_evBoxOk 0
      ⟨3631, 3663, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_55 :
    pcp020_evBoxOk 0
      ⟨3663, 3695, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_56 :
    pcp020_evBoxOk 0
      ⟨3695, 3727, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_57 :
    pcp020_evBoxOk 0
      ⟨3727, 3759, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_58 :
    pcp020_evBoxOk 0
      ⟨3759, 3791, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_59 :
    pcp020_evBoxOk 0
      ⟨3791, 3823, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_60 :
    pcp020_evBoxOk 0
      ⟨3823, 3855, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_61 :
    pcp020_evBoxOk 0
      ⟨3855, 3887, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_62 :
    pcp020_evBoxOk 0
      ⟨3887, 3919, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_63 :
    pcp020_evBoxOk 0
      ⟨3919, 3951, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_64 :
    pcp020_evBoxOk 0
      ⟨3951, 3983, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_65 :
    pcp020_evBoxOk 0
      ⟨3983, 4015, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_66 :
    pcp020_evBoxOk 0
      ⟨4015, 4047, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_67 :
    pcp020_evBoxOk 0
      ⟨4047, 4079, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_68 :
    pcp020_evBoxOk 0
      ⟨4079, 4111, 512, 21, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_69 :
    pcp020_evBoxOk 0
      ⟨4111, 4143, 512, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_70 :
    pcp020_evBoxOk 0
      ⟨4143, 4175, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_71 :
    pcp020_evBoxOk 0
      ⟨4175, 4207, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_72 :
    pcp020_evBoxOk 0
      ⟨4207, 4239, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_73 :
    pcp020_evBoxOk 0
      ⟨4239, 4271, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_74 :
    pcp020_evBoxOk 0
      ⟨4271, 4303, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_75 :
    pcp020_evBoxOk 0
      ⟨4303, 4335, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_76 :
    pcp020_evBoxOk 0
      ⟨4335, 4367, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_77 :
    pcp020_evBoxOk 0
      ⟨4367, 4399, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_78 :
    pcp020_evBoxOk 0
      ⟨4399, 4431, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_79 :
    pcp020_evBoxOk 0
      ⟨4431, 4463, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_80 :
    pcp020_evBoxOk 0
      ⟨4463, 4495, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_81 :
    pcp020_evBoxOk 0
      ⟨4495, 4527, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_82 :
    pcp020_evBoxOk 0
      ⟨4527, 4559, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_83 :
    pcp020_evBoxOk 0
      ⟨4559, 4591, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_84 :
    pcp020_evBoxOk 0
      ⟨4591, 4623, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_85 :
    pcp020_evBoxOk 0
      ⟨4623, 4655, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_86 :
    pcp020_evBoxOk 0
      ⟨4655, 4687, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_87 :
    pcp020_evBoxOk 0
      ⟨4687, 4719, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_88 :
    pcp020_evBoxOk 0
      ⟨4719, 4751, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_89 :
    pcp020_evBoxOk 0
      ⟨4751, 4783, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_90 :
    pcp020_evBoxOk 0
      ⟨4783, 4815, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_91 :
    pcp020_evBoxOk 0
      ⟨4815, 4847, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_92 :
    pcp020_evBoxOk 0
      ⟨4847, 4879, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_93 :
    pcp020_evBoxOk 0
      ⟨4879, 4911, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_94 :
    pcp020_evBoxOk 0
      ⟨4911, 4943, 512, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_95 :
    pcp020_evBoxOk 0
      ⟨4943, 4975, 512, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_96 :
    pcp020_evBoxOk 0
      ⟨4975, 5007, 512, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_97 :
    pcp020_evBoxOk 0
      ⟨5007, 5039, 512, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_98 :
    pcp020_evBoxOk 0
      ⟨5039, 5071, 512, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_99 :
    pcp020_evBoxOk 0
      ⟨5071, 5103, 512, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_100 :
    pcp020_evBoxOk 0
      ⟨5103, 5135, 512, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_101 :
    pcp020_evBoxOk 0
      ⟨5135, 5167, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_102 :
    pcp020_evBoxOk 0
      ⟨5167, 5199, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_103 :
    pcp020_evBoxOk 0
      ⟨5199, 5231, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_104 :
    pcp020_evBoxOk 0
      ⟨5231, 5263, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_105 :
    pcp020_evBoxOk 0
      ⟨5263, 5295, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_106 :
    pcp020_evBoxOk 0
      ⟨5295, 5327, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_107 :
    pcp020_evBoxOk 0
      ⟨5327, 5391, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_108 :
    pcp020_evBoxOk 0
      ⟨5391, 5455, 512, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_109 :
    pcp020_evBoxOk 0
      ⟨5455, 5519, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_110 :
    pcp020_evBoxOk 0
      ⟨5519, 5583, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_111 :
    pcp020_evBoxOk 0
      ⟨5583, 5647, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_112 :
    pcp020_evBoxOk 0
      ⟨5647, 5711, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_113 :
    pcp020_evBoxOk 0
      ⟨5711, 5775, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_114 :
    pcp020_evBoxOk 0
      ⟨5775, 5839, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_115 :
    pcp020_evBoxOk 0
      ⟨5839, 5903, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_116 :
    pcp020_evBoxOk 0
      ⟨5903, 5967, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_117 :
    pcp020_evBoxOk 0
      ⟨5967, 6031, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_118 :
    pcp020_evBoxOk 0
      ⟨6031, 6095, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_119 :
    pcp020_evBoxOk 0
      ⟨6095, 6159, 512, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_120 :
    pcp020_evBoxOk 0
      ⟨6159, 6223, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_121 :
    pcp020_evBoxOk 0
      ⟨6223, 6287, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_122 :
    pcp020_evBoxOk 0
      ⟨6287, 6351, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_123 :
    pcp020_evBoxOk 0
      ⟨6351, 6415, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_124 :
    pcp020_evBoxOk 0
      ⟨6415, 6543, 512, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_125 :
    pcp020_evBoxOk 0
      ⟨6543, 6671, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_126 :
    pcp020_evBoxOk 0
      ⟨6671, 6799, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_127 :
    pcp020_evBoxOk 0
      ⟨6799, 6927, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_128 :
    pcp020_evBoxOk 0
      ⟨6927, 7055, 512, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_129 :
    pcp020_evBoxOk 0
      ⟨7055, 7183, 512, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_130 :
    pcp020_evBoxOk 0
      ⟨7183, 7311, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_131 :
    pcp020_evBoxOk 0
      ⟨7311, 7439, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_132 :
    pcp020_evBoxOk 0
      ⟨7439, 7567, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_133 :
    pcp020_evBoxOk 0
      ⟨7567, 7695, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_134 :
    pcp020_evBoxOk 0
      ⟨7695, 7823, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_135 :
    pcp020_evBoxOk 0
      ⟨7823, 7951, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_136 :
    pcp020_evBoxOk 0
      ⟨7951, 8079, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_137 :
    pcp020_evBoxOk 0
      ⟨8079, 8207, 512, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_138 :
    pcp020_evBoxOk 0
      ⟨8207, 8335, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_139 :
    pcp020_evBoxOk 0
      ⟨8335, 8463, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_140 :
    pcp020_evBoxOk 0
      ⟨8463, 8591, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_141 :
    pcp020_evBoxOk 0
      ⟨8591, 8719, 512, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_142 :
    pcp020_evBoxOk 0
      ⟨8719, 8975, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_143 :
    pcp020_evBoxOk 0
      ⟨8975, 9231, 512, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_144 :
    pcp020_evBoxOk 0
      ⟨9231, 9487, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_145 :
    pcp020_evBoxOk 0
      ⟨9487, 9743, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_146 :
    pcp020_evBoxOk 0
      ⟨9743, 9999, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_147 :
    pcp020_evBoxOk 0
      ⟨9999, 10255, 512, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_148 :
    pcp020_evBoxOk 0
      ⟨10255, 10511, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_149 :
    pcp020_evBoxOk 0
      ⟨10511, 10767, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_150 :
    pcp020_evBoxOk 0
      ⟨10767, 11023, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_151 :
    pcp020_evBoxOk 0
      ⟨11023, 11279, 512, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_152 :
    pcp020_evBoxOk 0
      ⟨11279, 11535, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_153 :
    pcp020_evBoxOk 0
      ⟨11535, 11791, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_154 :
    pcp020_evBoxOk 0
      ⟨11791, 12047, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_155 :
    pcp020_evBoxOk 0
      ⟨12047, 12303, 512, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_156 :
    pcp020_evBoxOk 0
      ⟨12303, 12559, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_157 :
    pcp020_evBoxOk 0
      ⟨12559, 12815, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_158 :
    pcp020_evBoxOk 0
      ⟨12815, 13071, 512, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_159 :
    pcp020_evBoxOk 0
      ⟨13071, 13327, 512, 12, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_160 :
    pcp020_evBoxOk 0
      ⟨13327, 13839, 512, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_161 :
    pcp020_evBoxOk 0
      ⟨13839, 14351, 512, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_162 :
    pcp020_evBoxOk 0
      ⟨14351, 14863, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_163 :
    pcp020_evBoxOk 0
      ⟨14863, 15375, 512, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_164 :
    pcp020_evBoxOk 0
      ⟨15375, 15887, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_165 :
    pcp020_evBoxOk 0
      ⟨15887, 16399, 512, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_166 :
    pcp020_evBoxOk 0
      ⟨16399, 16911, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_167 :
    pcp020_evBoxOk 0
      ⟨16911, 17423, 512, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_168 :
    pcp020_evBoxOk 0
      ⟨17423, 17935, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_169 :
    pcp020_evBoxOk 0
      ⟨17935, 18447, 512, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_170 :
    pcp020_evBoxOk 0
      ⟨18447, 18959, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_171 :
    pcp020_evBoxOk 0
      ⟨18959, 19471, 512, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_172 :
    pcp020_evBoxOk 0
      ⟨19471, 19983, 512, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_173 :
    pcp020_evBoxOk 0
      ⟨19983, 20495, 512, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_174 :
    pcp020_evBoxOk 0
      ⟨20495, 21007, 512, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_175 :
    pcp020_evBoxOk 0
      ⟨21007, 21519, 512, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_176 :
    pcp020_evBoxOk 0
      ⟨21519, 22031, 512, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_177 :
    pcp020_evBoxOk 0
      ⟨22031, 22543, 512, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_178 :
    pcp020_evBoxOk 0
      ⟨22543, 23055, 512, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_179 :
    pcp020_evBoxOk 0
      ⟨23055, 24079, 512, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp020_ev0_s1_180 :
    pcp020_evBoxOk 0
      ⟨24079, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp020_ev0_s1_boxes_c0 : List EvenFastBox :=
  [⟨1801, 1803, 512, 27, 8, 1⟩, ⟨1803, 1807, 512, 23, 8, 1⟩, ⟨1807, 1815, 512, 23, 8, 2⟩,
   ⟨1815, 1823, 512, 23, 7, 1⟩, ⟨1823, 1831, 512, 23, 7, 1⟩, ⟨1831, 1839, 512, 23, 7, 1⟩,
   ⟨1839, 1855, 512, 23, 8, 1⟩, ⟨1855, 1871, 512, 23, 7, 1⟩, ⟨1871, 1887, 512, 23, 6, 1⟩,
   ⟨1887, 1903, 512, 23, 6, 1⟩, ⟨1903, 1919, 512, 23, 6, 1⟩, ⟨1919, 1935, 512, 23, 6, 1⟩,
   ⟨1935, 1967, 512, 23, 7, 1⟩, ⟨1967, 1999, 512, 23, 6, 1⟩, ⟨1999, 2031, 512, 23, 6, 1⟩,
   ⟨2031, 2063, 512, 23, 5, 1⟩, ⟨2063, 2095, 512, 22, 5, 1⟩, ⟨2095, 2127, 512, 22, 5, 1⟩,
   ⟨2127, 2159, 512, 22, 5, 1⟩, ⟨2159, 2191, 512, 22, 5, 1⟩, ⟨2191, 2223, 512, 22, 5, 1⟩,
   ⟨2223, 2255, 512, 22, 5, 1⟩, ⟨2255, 2287, 512, 22, 5, 1⟩, ⟨2287, 2319, 512, 22, 5, 1⟩,
   ⟨2319, 2351, 512, 22, 5, 1⟩, ⟨2351, 2383, 512, 22, 5, 1⟩, ⟨2383, 2415, 512, 22, 5, 1⟩,
   ⟨2415, 2447, 512, 22, 5, 1⟩, ⟨2447, 2479, 512, 22, 5, 1⟩, ⟨2479, 2511, 512, 22, 5, 1⟩,
   ⟨2511, 2575, 512, 22, 7, 1⟩, ⟨2575, 2639, 512, 22, 6, 1⟩, ⟨2639, 2703, 512, 22, 6, 1⟩,
   ⟨2703, 2767, 512, 22, 6, 1⟩, ⟨2767, 2831, 512, 22, 5, 1⟩, ⟨2831, 2895, 512, 22, 5, 1⟩,
   ⟨2895, 2959, 512, 22, 5, 1⟩, ⟨2959, 3023, 512, 22, 6, 1⟩, ⟨3023, 3087, 512, 22, 6, 1⟩,
   ⟨3087, 3151, 512, 21, 6, 1⟩, ⟨3151, 3215, 512, 21, 7, 2⟩, ⟨3215, 3247, 512, 21, 4, 1⟩,
   ⟨3247, 3279, 512, 21, 4, 1⟩, ⟨3279, 3311, 512, 21, 4, 1⟩, ⟨3311, 3343, 512, 21, 4, 1⟩,
   ⟨3343, 3375, 512, 21, 4, 1⟩, ⟨3375, 3407, 512, 21, 4, 1⟩, ⟨3407, 3439, 512, 21, 4, 1⟩,
   ⟨3439, 3471, 512, 21, 4, 1⟩, ⟨3471, 3503, 512, 21, 4, 1⟩, ⟨3503, 3535, 512, 21, 4, 1⟩,
   ⟨3535, 3567, 512, 21, 4, 1⟩, ⟨3567, 3599, 512, 21, 4, 1⟩, ⟨3599, 3631, 512, 21, 4, 1⟩,
   ⟨3631, 3663, 512, 21, 4, 1⟩, ⟨3663, 3695, 512, 21, 4, 1⟩, ⟨3695, 3727, 512, 21, 4, 1⟩,
   ⟨3727, 3759, 512, 21, 4, 1⟩, ⟨3759, 3791, 512, 21, 4, 1⟩, ⟨3791, 3823, 512, 21, 4, 1⟩]
def pcp020_ev0_s1_boxes_c1 : List EvenFastBox :=
  [⟨3823, 3855, 512, 21, 4, 1⟩, ⟨3855, 3887, 512, 21, 4, 1⟩, ⟨3887, 3919, 512, 21, 4, 1⟩,
   ⟨3919, 3951, 512, 21, 4, 1⟩, ⟨3951, 3983, 512, 21, 4, 1⟩, ⟨3983, 4015, 512, 21, 4, 1⟩,
   ⟨4015, 4047, 512, 21, 4, 1⟩, ⟨4047, 4079, 512, 21, 4, 1⟩, ⟨4079, 4111, 512, 21, 4, 1⟩,
   ⟨4111, 4143, 512, 20, 4, 1⟩, ⟨4143, 4175, 512, 20, 5, 1⟩, ⟨4175, 4207, 512, 20, 5, 1⟩,
   ⟨4207, 4239, 512, 20, 5, 1⟩, ⟨4239, 4271, 512, 20, 5, 1⟩, ⟨4271, 4303, 512, 20, 5, 1⟩,
   ⟨4303, 4335, 512, 20, 5, 1⟩, ⟨4335, 4367, 512, 20, 5, 1⟩, ⟨4367, 4399, 512, 20, 5, 1⟩,
   ⟨4399, 4431, 512, 20, 5, 1⟩, ⟨4431, 4463, 512, 20, 5, 1⟩, ⟨4463, 4495, 512, 20, 5, 1⟩,
   ⟨4495, 4527, 512, 20, 5, 1⟩, ⟨4527, 4559, 512, 20, 5, 1⟩, ⟨4559, 4591, 512, 20, 5, 1⟩,
   ⟨4591, 4623, 512, 20, 5, 1⟩, ⟨4623, 4655, 512, 20, 5, 1⟩, ⟨4655, 4687, 512, 20, 5, 1⟩,
   ⟨4687, 4719, 512, 20, 5, 1⟩, ⟨4719, 4751, 512, 20, 5, 1⟩, ⟨4751, 4783, 512, 20, 5, 1⟩,
   ⟨4783, 4815, 512, 20, 5, 1⟩, ⟨4815, 4847, 512, 20, 5, 1⟩, ⟨4847, 4879, 512, 20, 5, 1⟩,
   ⟨4879, 4911, 512, 20, 5, 1⟩, ⟨4911, 4943, 512, 20, 5, 1⟩, ⟨4943, 4975, 512, 20, 4, 1⟩,
   ⟨4975, 5007, 512, 20, 4, 1⟩, ⟨5007, 5039, 512, 20, 4, 1⟩, ⟨5039, 5071, 512, 20, 4, 1⟩,
   ⟨5071, 5103, 512, 20, 4, 1⟩, ⟨5103, 5135, 512, 20, 4, 1⟩, ⟨5135, 5167, 512, 19, 4, 1⟩,
   ⟨5167, 5199, 512, 19, 4, 1⟩, ⟨5199, 5231, 512, 19, 4, 1⟩, ⟨5231, 5263, 512, 19, 4, 1⟩,
   ⟨5263, 5295, 512, 19, 4, 1⟩, ⟨5295, 5327, 512, 19, 4, 1⟩, ⟨5327, 5391, 512, 19, 5, 1⟩,
   ⟨5391, 5455, 512, 19, 5, 1⟩, ⟨5455, 5519, 512, 19, 4, 1⟩, ⟨5519, 5583, 512, 19, 4, 1⟩,
   ⟨5583, 5647, 512, 19, 4, 1⟩, ⟨5647, 5711, 512, 19, 4, 1⟩, ⟨5711, 5775, 512, 19, 4, 1⟩,
   ⟨5775, 5839, 512, 19, 4, 1⟩, ⟨5839, 5903, 512, 19, 4, 1⟩, ⟨5903, 5967, 512, 19, 4, 1⟩,
   ⟨5967, 6031, 512, 19, 4, 1⟩, ⟨6031, 6095, 512, 19, 4, 1⟩, ⟨6095, 6159, 512, 19, 4, 1⟩]
def pcp020_ev0_s1_boxes_c2 : List EvenFastBox :=
  [⟨6159, 6223, 512, 18, 3, 1⟩, ⟨6223, 6287, 512, 18, 3, 1⟩, ⟨6287, 6351, 512, 18, 3, 1⟩,
   ⟨6351, 6415, 512, 18, 3, 1⟩, ⟨6415, 6543, 512, 18, 5, 1⟩, ⟨6543, 6671, 512, 18, 4, 1⟩,
   ⟨6671, 6799, 512, 18, 4, 1⟩, ⟨6799, 6927, 512, 18, 4, 1⟩, ⟨6927, 7055, 512, 18, 4, 1⟩,
   ⟨7055, 7183, 512, 18, 3, 1⟩, ⟨7183, 7311, 512, 17, 3, 1⟩, ⟨7311, 7439, 512, 17, 3, 1⟩,
   ⟨7439, 7567, 512, 17, 3, 1⟩, ⟨7567, 7695, 512, 17, 3, 1⟩, ⟨7695, 7823, 512, 17, 3, 1⟩,
   ⟨7823, 7951, 512, 17, 3, 1⟩, ⟨7951, 8079, 512, 17, 3, 1⟩, ⟨8079, 8207, 512, 17, 3, 1⟩,
   ⟨8207, 8335, 512, 16, 3, 1⟩, ⟨8335, 8463, 512, 16, 3, 1⟩, ⟨8463, 8591, 512, 16, 3, 1⟩,
   ⟨8591, 8719, 512, 16, 3, 1⟩, ⟨8719, 8975, 512, 16, 4, 1⟩, ⟨8975, 9231, 512, 16, 4, 1⟩,
   ⟨9231, 9487, 512, 15, 3, 1⟩, ⟨9487, 9743, 512, 15, 3, 1⟩, ⟨9743, 9999, 512, 15, 3, 1⟩,
   ⟨9999, 10255, 512, 15, 3, 1⟩, ⟨10255, 10511, 512, 14, 3, 1⟩, ⟨10511, 10767, 512, 14, 3, 1⟩,
   ⟨10767, 11023, 512, 14, 3, 1⟩, ⟨11023, 11279, 512, 14, 3, 1⟩, ⟨11279, 11535, 512, 13, 3, 1⟩,
   ⟨11535, 11791, 512, 13, 3, 1⟩, ⟨11791, 12047, 512, 13, 3, 1⟩, ⟨12047, 12303, 512, 13, 3, 1⟩,
   ⟨12303, 12559, 512, 12, 3, 1⟩, ⟨12559, 12815, 512, 12, 3, 1⟩, ⟨12815, 13071, 512, 12, 3, 1⟩,
   ⟨13071, 13327, 512, 12, 2, 1⟩, ⟨13327, 13839, 512, 11, 4, 1⟩, ⟨13839, 14351, 512, 11, 3, 1⟩,
   ⟨14351, 14863, 512, 10, 3, 1⟩, ⟨14863, 15375, 512, 10, 3, 1⟩, ⟨15375, 15887, 512, 9, 3, 1⟩,
   ⟨15887, 16399, 512, 9, 3, 1⟩, ⟨16399, 16911, 512, 8, 3, 1⟩, ⟨16911, 17423, 512, 8, 3, 1⟩,
   ⟨17423, 17935, 512, 7, 3, 1⟩, ⟨17935, 18447, 512, 7, 3, 1⟩, ⟨18447, 18959, 512, 6, 3, 1⟩,
   ⟨18959, 19471, 512, 6, 3, 1⟩, ⟨19471, 19983, 512, 5, 3, 1⟩, ⟨19983, 20495, 512, 5, 2, 1⟩,
   ⟨20495, 21007, 512, 4, 2, 1⟩, ⟨21007, 21519, 512, 4, 4, 0⟩, ⟨21519, 22031, 512, 3, 3, 0⟩,
   ⟨22031, 22543, 512, 3, 3, 0⟩, ⟨22543, 23055, 512, 2, 2, 0⟩, ⟨23055, 24079, 512, 2, 2, 1⟩]
def pcp020_ev0_s1_boxes_c3 : List EvenFastBox :=
  [⟨24079, 24576, 512, 1, 1, 0⟩]
def pcp020_ev0_s1_boxes : List EvenFastBox :=
  pcp020_ev0_s1_boxes_c0 ++ pcp020_ev0_s1_boxes_c1 ++ pcp020_ev0_s1_boxes_c2 ++
  pcp020_ev0_s1_boxes_c3
private theorem pcp020_ev0_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      3823 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      1801 512 (pcp020_ev0_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_59 <|
  hr
private theorem pcp020_ev0_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      6159 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      3823 512 (pcp020_ev0_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_119 <|
  hr
private theorem pcp020_ev0_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      24079 512 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      6159 512 (pcp020_ev0_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_179 <|
  hr
private theorem pcp020_ev0_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      24079 512 pcp020_ev0_s1_boxes_c3 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp020_ev0_s1_180 <|
  checkEvenSegFast_nil (by decide)
theorem pcp020_ev0_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp020_m11 pcp020_m12 pcp020_m22
      pcp020_m11Col pcp020_m12Col pcp020_m22Col
      pcp020_hsI pcp020_hσI pcp020_heI
      0 48 1 24576 512
      1801 512 pcp020_ev0_s1_boxes = true :=
  pcp020_ev0_s1_ok_s0 <|
  pcp020_ev0_s1_ok_s1 <|
  pcp020_ev0_s1_ok_s2 <|
  pcp020_ev0_s1_ok_last

theorem pcp020_ev0_s1 :
    OnRect 515 517 1270 1280 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 0
        1801 512 24576 512) :=
  pcp020_evenSeg 0 1801 512 (by decide) 24576 512 (by decide)
    pcp020_ev0_s1_boxes rfl pcp020_ev0_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
