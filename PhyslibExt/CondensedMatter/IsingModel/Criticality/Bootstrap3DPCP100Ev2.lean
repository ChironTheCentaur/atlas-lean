/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Even Continuum Chunk 2 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_ev4_s0_0 :
    pcp100_evBoxOk 4
      ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_1 :
    pcp100_evBoxOk 4
      ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_2 :
    pcp100_evBoxOk 4
      ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_3 :
    pcp100_evBoxOk 4
      ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_4 :
    pcp100_evBoxOk 4
      ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_5 :
    pcp100_evBoxOk 4
      ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_6 :
    pcp100_evBoxOk 4
      ⟨331, 333, 64, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_7 :
    pcp100_evBoxOk 4
      ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_8 :
    pcp100_evBoxOk 4
      ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_9 :
    pcp100_evBoxOk 4
      ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_10 :
    pcp100_evBoxOk 4
      ⟨336, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_11 :
    pcp100_evBoxOk 4
      ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_12 :
    pcp100_evBoxOk 4
      ⟨338, 339, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_13 :
    pcp100_evBoxOk 4
      ⟨678, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_14 :
    pcp100_evBoxOk 4
      ⟨679, 680, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_15 :
    pcp100_evBoxOk 4
      ⟨680, 681, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_16 :
    pcp100_evBoxOk 4
      ⟨681, 682, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_17 :
    pcp100_evBoxOk 4
      ⟨1364, 1365, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_18 :
    pcp100_evBoxOk 4
      ⟨1365, 1366, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_19 :
    pcp100_evBoxOk 4
      ⟨2732, 2733, 512, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s0_20 :
    pcp100_evBoxOk 4
      ⟨2733, 2734, 512, 26, 8, 2⟩ = true := by
  decide +kernel
def pcp100_ev4_s0_boxes : List EvenFastBox :=
  [⟨320, 321, 64, 22, 6, 1⟩, ⟨321, 323, 64, 22, 6, 1⟩, ⟨323, 325, 64, 22, 5, 1⟩,
   ⟨325, 327, 64, 22, 6, 1⟩, ⟨327, 329, 64, 22, 6, 1⟩, ⟨329, 331, 64, 22, 6, 1⟩,
   ⟨331, 333, 64, 22, 8, 1⟩, ⟨333, 334, 64, 22, 6, 1⟩, ⟨334, 335, 64, 22, 6, 1⟩,
   ⟨335, 336, 64, 22, 6, 1⟩, ⟨336, 337, 64, 22, 7, 1⟩, ⟨337, 338, 64, 22, 7, 1⟩,
   ⟨338, 339, 64, 22, 7, 2⟩, ⟨678, 679, 128, 22, 7, 1⟩, ⟨679, 680, 128, 22, 7, 1⟩,
   ⟨680, 681, 128, 22, 7, 2⟩, ⟨681, 682, 128, 22, 7, 2⟩, ⟨1364, 1365, 256, 26, 7, 2⟩,
   ⟨1365, 1366, 256, 26, 8, 2⟩, ⟨2732, 2733, 512, 26, 8, 2⟩, ⟨2733, 2734, 512, 26, 8, 2⟩]
theorem pcp100_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 2734 512 320 64 pcp100_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp100_ev4_s0 :
    OnRect 1024 1027 2580 2600 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 4
        320 64 2734 512) :=
  pcp100_evenSeg 4 320 64 (by decide) 2734 512 (by decide)
    pcp100_ev4_s0_boxes rfl pcp100_ev4_s0_ok

theorem pcp100_ev4_s1_0 :
    pcp100_evBoxOk 4
      ⟨1383, 1384, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_1 :
    pcp100_evBoxOk 4
      ⟨692, 693, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_2 :
    pcp100_evBoxOk 4
      ⟨693, 694, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_3 :
    pcp100_evBoxOk 4
      ⟨694, 695, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_4 :
    pcp100_evBoxOk 4
      ⟨695, 696, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_5 :
    pcp100_evBoxOk 4
      ⟨696, 697, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_6 :
    pcp100_evBoxOk 4
      ⟨697, 699, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_7 :
    pcp100_evBoxOk 4
      ⟨699, 701, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_8 :
    pcp100_evBoxOk 4
      ⟨701, 703, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_9 :
    pcp100_evBoxOk 4
      ⟨703, 705, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_10 :
    pcp100_evBoxOk 4
      ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_11 :
    pcp100_evBoxOk 4
      ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_12 :
    pcp100_evBoxOk 4
      ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_13 :
    pcp100_evBoxOk 4
      ⟨711, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_14 :
    pcp100_evBoxOk 4
      ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_15 :
    pcp100_evBoxOk 4
      ⟨715, 719, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_16 :
    pcp100_evBoxOk 4
      ⟨719, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_17 :
    pcp100_evBoxOk 4
      ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_18 :
    pcp100_evBoxOk 4
      ⟨727, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_19 :
    pcp100_evBoxOk 4
      ⟨731, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_20 :
    pcp100_evBoxOk 4
      ⟨735, 739, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_21 :
    pcp100_evBoxOk 4
      ⟨739, 743, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_22 :
    pcp100_evBoxOk 4
      ⟨743, 747, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_23 :
    pcp100_evBoxOk 4
      ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_24 :
    pcp100_evBoxOk 4
      ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_25 :
    pcp100_evBoxOk 4
      ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_26 :
    pcp100_evBoxOk 4
      ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_27 :
    pcp100_evBoxOk 4
      ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_28 :
    pcp100_evBoxOk 4
      ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_29 :
    pcp100_evBoxOk 4
      ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_30 :
    pcp100_evBoxOk 4
      ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_31 :
    pcp100_evBoxOk 4
      ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_32 :
    pcp100_evBoxOk 4
      ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_33 :
    pcp100_evBoxOk 4
      ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_34 :
    pcp100_evBoxOk 4
      ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_35 :
    pcp100_evBoxOk 4
      ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_36 :
    pcp100_evBoxOk 4
      ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_37 :
    pcp100_evBoxOk 4
      ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_38 :
    pcp100_evBoxOk 4
      ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_39 :
    pcp100_evBoxOk 4
      ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_40 :
    pcp100_evBoxOk 4
      ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_41 :
    pcp100_evBoxOk 4
      ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_42 :
    pcp100_evBoxOk 4
      ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_43 :
    pcp100_evBoxOk 4
      ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_44 :
    pcp100_evBoxOk 4
      ⟨831, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_45 :
    pcp100_evBoxOk 4
      ⟨835, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_46 :
    pcp100_evBoxOk 4
      ⟨839, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_47 :
    pcp100_evBoxOk 4
      ⟨843, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_48 :
    pcp100_evBoxOk 4
      ⟨847, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_49 :
    pcp100_evBoxOk 4
      ⟨851, 855, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_50 :
    pcp100_evBoxOk 4
      ⟨855, 859, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_51 :
    pcp100_evBoxOk 4
      ⟨859, 863, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_52 :
    pcp100_evBoxOk 4
      ⟨863, 867, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_53 :
    pcp100_evBoxOk 4
      ⟨867, 871, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_54 :
    pcp100_evBoxOk 4
      ⟨871, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_55 :
    pcp100_evBoxOk 4
      ⟨875, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_56 :
    pcp100_evBoxOk 4
      ⟨879, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_57 :
    pcp100_evBoxOk 4
      ⟨883, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_58 :
    pcp100_evBoxOk 4
      ⟨887, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_59 :
    pcp100_evBoxOk 4
      ⟨891, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_60 :
    pcp100_evBoxOk 4
      ⟨895, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_61 :
    pcp100_evBoxOk 4
      ⟨899, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_62 :
    pcp100_evBoxOk 4
      ⟨903, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_63 :
    pcp100_evBoxOk 4
      ⟨907, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_64 :
    pcp100_evBoxOk 4
      ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_65 :
    pcp100_evBoxOk 4
      ⟨915, 919, 128, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_66 :
    pcp100_evBoxOk 4
      ⟨919, 923, 128, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_67 :
    pcp100_evBoxOk 4
      ⟨923, 927, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_68 :
    pcp100_evBoxOk 4
      ⟨927, 931, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_69 :
    pcp100_evBoxOk 4
      ⟨931, 935, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_70 :
    pcp100_evBoxOk 4
      ⟨935, 939, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_71 :
    pcp100_evBoxOk 4
      ⟨939, 943, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_72 :
    pcp100_evBoxOk 4
      ⟨943, 947, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_73 :
    pcp100_evBoxOk 4
      ⟨947, 951, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_74 :
    pcp100_evBoxOk 4
      ⟨951, 955, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_75 :
    pcp100_evBoxOk 4
      ⟨955, 959, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_76 :
    pcp100_evBoxOk 4
      ⟨959, 963, 128, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_77 :
    pcp100_evBoxOk 4
      ⟨963, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_78 :
    pcp100_evBoxOk 4
      ⟨967, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_79 :
    pcp100_evBoxOk 4
      ⟨971, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_80 :
    pcp100_evBoxOk 4
      ⟨975, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_81 :
    pcp100_evBoxOk 4
      ⟨979, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_82 :
    pcp100_evBoxOk 4
      ⟨983, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_83 :
    pcp100_evBoxOk 4
      ⟨987, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_84 :
    pcp100_evBoxOk 4
      ⟨991, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_85 :
    pcp100_evBoxOk 4
      ⟨995, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_86 :
    pcp100_evBoxOk 4
      ⟨999, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_87 :
    pcp100_evBoxOk 4
      ⟨1003, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_88 :
    pcp100_evBoxOk 4
      ⟨1007, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_89 :
    pcp100_evBoxOk 4
      ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_90 :
    pcp100_evBoxOk 4
      ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_91 :
    pcp100_evBoxOk 4
      ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_92 :
    pcp100_evBoxOk 4
      ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_93 :
    pcp100_evBoxOk 4
      ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_94 :
    pcp100_evBoxOk 4
      ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_95 :
    pcp100_evBoxOk 4
      ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_96 :
    pcp100_evBoxOk 4
      ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_97 :
    pcp100_evBoxOk 4
      ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_98 :
    pcp100_evBoxOk 4
      ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_99 :
    pcp100_evBoxOk 4
      ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_100 :
    pcp100_evBoxOk 4
      ⟨1055, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_101 :
    pcp100_evBoxOk 4
      ⟨1059, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_102 :
    pcp100_evBoxOk 4
      ⟨1063, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_103 :
    pcp100_evBoxOk 4
      ⟨1067, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_104 :
    pcp100_evBoxOk 4
      ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_105 :
    pcp100_evBoxOk 4
      ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_106 :
    pcp100_evBoxOk 4
      ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_107 :
    pcp100_evBoxOk 4
      ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_108 :
    pcp100_evBoxOk 4
      ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_109 :
    pcp100_evBoxOk 4
      ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_110 :
    pcp100_evBoxOk 4
      ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_111 :
    pcp100_evBoxOk 4
      ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_112 :
    pcp100_evBoxOk 4
      ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_113 :
    pcp100_evBoxOk 4
      ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_114 :
    pcp100_evBoxOk 4
      ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_115 :
    pcp100_evBoxOk 4
      ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_116 :
    pcp100_evBoxOk 4
      ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_117 :
    pcp100_evBoxOk 4
      ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_118 :
    pcp100_evBoxOk 4
      ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_119 :
    pcp100_evBoxOk 4
      ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_120 :
    pcp100_evBoxOk 4
      ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_121 :
    pcp100_evBoxOk 4
      ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_122 :
    pcp100_evBoxOk 4
      ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_123 :
    pcp100_evBoxOk 4
      ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_124 :
    pcp100_evBoxOk 4
      ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_125 :
    pcp100_evBoxOk 4
      ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_126 :
    pcp100_evBoxOk 4
      ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_127 :
    pcp100_evBoxOk 4
      ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_128 :
    pcp100_evBoxOk 4
      ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_129 :
    pcp100_evBoxOk 4
      ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_130 :
    pcp100_evBoxOk 4
      ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_131 :
    pcp100_evBoxOk 4
      ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_132 :
    pcp100_evBoxOk 4
      ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_133 :
    pcp100_evBoxOk 4
      ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_134 :
    pcp100_evBoxOk 4
      ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_135 :
    pcp100_evBoxOk 4
      ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_136 :
    pcp100_evBoxOk 4
      ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_137 :
    pcp100_evBoxOk 4
      ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_138 :
    pcp100_evBoxOk 4
      ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_139 :
    pcp100_evBoxOk 4
      ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_140 :
    pcp100_evBoxOk 4
      ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_141 :
    pcp100_evBoxOk 4
      ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_142 :
    pcp100_evBoxOk 4
      ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_143 :
    pcp100_evBoxOk 4
      ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_144 :
    pcp100_evBoxOk 4
      ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_145 :
    pcp100_evBoxOk 4
      ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_146 :
    pcp100_evBoxOk 4
      ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_147 :
    pcp100_evBoxOk 4
      ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_148 :
    pcp100_evBoxOk 4
      ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_149 :
    pcp100_evBoxOk 4
      ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_150 :
    pcp100_evBoxOk 4
      ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_151 :
    pcp100_evBoxOk 4
      ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_152 :
    pcp100_evBoxOk 4
      ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_153 :
    pcp100_evBoxOk 4
      ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_154 :
    pcp100_evBoxOk 4
      ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_155 :
    pcp100_evBoxOk 4
      ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_156 :
    pcp100_evBoxOk 4
      ⟨1279, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_157 :
    pcp100_evBoxOk 4
      ⟨1283, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_158 :
    pcp100_evBoxOk 4
      ⟨1287, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_159 :
    pcp100_evBoxOk 4
      ⟨1291, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_160 :
    pcp100_evBoxOk 4
      ⟨1295, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_161 :
    pcp100_evBoxOk 4
      ⟨1299, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_162 :
    pcp100_evBoxOk 4
      ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_163 :
    pcp100_evBoxOk 4
      ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_164 :
    pcp100_evBoxOk 4
      ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_165 :
    pcp100_evBoxOk 4
      ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_166 :
    pcp100_evBoxOk 4
      ⟨1319, 1327, 128, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_167 :
    pcp100_evBoxOk 4
      ⟨1327, 1335, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_168 :
    pcp100_evBoxOk 4
      ⟨1335, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_169 :
    pcp100_evBoxOk 4
      ⟨1343, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_170 :
    pcp100_evBoxOk 4
      ⟨1351, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_171 :
    pcp100_evBoxOk 4
      ⟨1359, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_172 :
    pcp100_evBoxOk 4
      ⟨1367, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_173 :
    pcp100_evBoxOk 4
      ⟨1375, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_174 :
    pcp100_evBoxOk 4
      ⟨1383, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_175 :
    pcp100_evBoxOk 4
      ⟨1391, 1399, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_176 :
    pcp100_evBoxOk 4
      ⟨1399, 1407, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_177 :
    pcp100_evBoxOk 4
      ⟨1407, 1415, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_178 :
    pcp100_evBoxOk 4
      ⟨1415, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_179 :
    pcp100_evBoxOk 4
      ⟨1423, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_180 :
    pcp100_evBoxOk 4
      ⟨1431, 1439, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_181 :
    pcp100_evBoxOk 4
      ⟨1439, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_182 :
    pcp100_evBoxOk 4
      ⟨1447, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_183 :
    pcp100_evBoxOk 4
      ⟨1455, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_184 :
    pcp100_evBoxOk 4
      ⟨1463, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_185 :
    pcp100_evBoxOk 4
      ⟨1471, 1487, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_186 :
    pcp100_evBoxOk 4
      ⟨1487, 1503, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_187 :
    pcp100_evBoxOk 4
      ⟨1503, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_188 :
    pcp100_evBoxOk 4
      ⟨1519, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_189 :
    pcp100_evBoxOk 4
      ⟨1535, 1551, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_190 :
    pcp100_evBoxOk 4
      ⟨1551, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_191 :
    pcp100_evBoxOk 4
      ⟨1567, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_192 :
    pcp100_evBoxOk 4
      ⟨1583, 1599, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_193 :
    pcp100_evBoxOk 4
      ⟨1599, 1615, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_194 :
    pcp100_evBoxOk 4
      ⟨1615, 1631, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_195 :
    pcp100_evBoxOk 4
      ⟨1631, 1647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_196 :
    pcp100_evBoxOk 4
      ⟨1647, 1663, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_197 :
    pcp100_evBoxOk 4
      ⟨1663, 1679, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_198 :
    pcp100_evBoxOk 4
      ⟨1679, 1695, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_199 :
    pcp100_evBoxOk 4
      ⟨1695, 1711, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_200 :
    pcp100_evBoxOk 4
      ⟨1711, 1727, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_201 :
    pcp100_evBoxOk 4
      ⟨1727, 1743, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_202 :
    pcp100_evBoxOk 4
      ⟨1743, 1759, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_203 :
    pcp100_evBoxOk 4
      ⟨1759, 1775, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_204 :
    pcp100_evBoxOk 4
      ⟨1775, 1807, 128, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_205 :
    pcp100_evBoxOk 4
      ⟨1807, 1839, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_206 :
    pcp100_evBoxOk 4
      ⟨1839, 1871, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_207 :
    pcp100_evBoxOk 4
      ⟨1871, 1903, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_208 :
    pcp100_evBoxOk 4
      ⟨1903, 1935, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_209 :
    pcp100_evBoxOk 4
      ⟨1935, 1967, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_210 :
    pcp100_evBoxOk 4
      ⟨1967, 1999, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_211 :
    pcp100_evBoxOk 4
      ⟨1999, 2031, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_212 :
    pcp100_evBoxOk 4
      ⟨2031, 2063, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_213 :
    pcp100_evBoxOk 4
      ⟨2063, 2095, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_214 :
    pcp100_evBoxOk 4
      ⟨2095, 2127, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_215 :
    pcp100_evBoxOk 4
      ⟨2127, 2159, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_216 :
    pcp100_evBoxOk 4
      ⟨2159, 2191, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_217 :
    pcp100_evBoxOk 4
      ⟨2191, 2223, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_218 :
    pcp100_evBoxOk 4
      ⟨2223, 2255, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_219 :
    pcp100_evBoxOk 4
      ⟨2255, 2287, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_220 :
    pcp100_evBoxOk 4
      ⟨2287, 2319, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_221 :
    pcp100_evBoxOk 4
      ⟨2319, 2351, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_222 :
    pcp100_evBoxOk 4
      ⟨2351, 2383, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_223 :
    pcp100_evBoxOk 4
      ⟨2383, 2447, 128, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_224 :
    pcp100_evBoxOk 4
      ⟨2447, 2511, 128, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_225 :
    pcp100_evBoxOk 4
      ⟨2511, 2575, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_226 :
    pcp100_evBoxOk 4
      ⟨2575, 2639, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_227 :
    pcp100_evBoxOk 4
      ⟨2639, 2703, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_228 :
    pcp100_evBoxOk 4
      ⟨2703, 2767, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_229 :
    pcp100_evBoxOk 4
      ⟨2767, 2831, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_230 :
    pcp100_evBoxOk 4
      ⟨2831, 2895, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_231 :
    pcp100_evBoxOk 4
      ⟨2895, 2959, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_232 :
    pcp100_evBoxOk 4
      ⟨2959, 3023, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_233 :
    pcp100_evBoxOk 4
      ⟨3023, 3087, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_234 :
    pcp100_evBoxOk 4
      ⟨3087, 3151, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_235 :
    pcp100_evBoxOk 4
      ⟨3151, 3215, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_236 :
    pcp100_evBoxOk 4
      ⟨3215, 3279, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_237 :
    pcp100_evBoxOk 4
      ⟨3279, 3343, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_238 :
    pcp100_evBoxOk 4
      ⟨3343, 3407, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_239 :
    pcp100_evBoxOk 4
      ⟨3407, 3471, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_240 :
    pcp100_evBoxOk 4
      ⟨3471, 3535, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_241 :
    pcp100_evBoxOk 4
      ⟨3535, 3599, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_242 :
    pcp100_evBoxOk 4
      ⟨3599, 3663, 128, 10, 2, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_243 :
    pcp100_evBoxOk 4
      ⟨3663, 3791, 128, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_244 :
    pcp100_evBoxOk 4
      ⟨3791, 3919, 128, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_245 :
    pcp100_evBoxOk 4
      ⟨3919, 4047, 128, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_246 :
    pcp100_evBoxOk 4
      ⟨4047, 4175, 128, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_247 :
    pcp100_evBoxOk 4
      ⟨4175, 4303, 128, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_248 :
    pcp100_evBoxOk 4
      ⟨4303, 4431, 128, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_249 :
    pcp100_evBoxOk 4
      ⟨4431, 4559, 128, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_250 :
    pcp100_evBoxOk 4
      ⟨4559, 4687, 128, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_251 :
    pcp100_evBoxOk 4
      ⟨4687, 4815, 128, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_252 :
    pcp100_evBoxOk 4
      ⟨4815, 4943, 128, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_253 :
    pcp100_evBoxOk 4
      ⟨4943, 5071, 128, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_254 :
    pcp100_evBoxOk 4
      ⟨5071, 5199, 128, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_255 :
    pcp100_evBoxOk 4
      ⟨5199, 5327, 128, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_256 :
    pcp100_evBoxOk 4
      ⟨5327, 5455, 128, 4, 2, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_257 :
    pcp100_evBoxOk 4
      ⟨5455, 5583, 128, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_258 :
    pcp100_evBoxOk 4
      ⟨5583, 5711, 128, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_259 :
    pcp100_evBoxOk 4
      ⟨5711, 5839, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_260 :
    pcp100_evBoxOk 4
      ⟨5839, 5967, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp100_ev4_s1_261 :
    pcp100_evBoxOk 4
      ⟨5967, 6144, 128, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp100_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨1383, 1384, 256, 26, 7, 2⟩, ⟨692, 693, 128, 22, 8, 2⟩, ⟨693, 694, 128, 22, 7, 2⟩,
   ⟨694, 695, 128, 22, 7, 2⟩, ⟨695, 696, 128, 22, 8, 1⟩, ⟨696, 697, 128, 22, 7, 1⟩,
   ⟨697, 699, 128, 22, 8, 2⟩, ⟨699, 701, 128, 22, 7, 2⟩, ⟨701, 703, 128, 22, 7, 1⟩,
   ⟨703, 705, 128, 22, 7, 1⟩, ⟨705, 707, 128, 22, 6, 1⟩, ⟨707, 709, 128, 22, 6, 1⟩,
   ⟨709, 711, 128, 22, 6, 1⟩, ⟨711, 713, 128, 22, 6, 1⟩, ⟨713, 715, 128, 22, 6, 1⟩,
   ⟨715, 719, 128, 22, 7, 2⟩, ⟨719, 723, 128, 22, 7, 1⟩, ⟨723, 727, 128, 22, 6, 1⟩,
   ⟨727, 731, 128, 22, 6, 1⟩, ⟨731, 735, 128, 22, 6, 1⟩, ⟨735, 739, 128, 22, 6, 1⟩,
   ⟨739, 743, 128, 22, 6, 1⟩, ⟨743, 747, 128, 22, 6, 1⟩, ⟨747, 751, 128, 22, 5, 1⟩,
   ⟨751, 755, 128, 22, 5, 1⟩, ⟨755, 759, 128, 22, 5, 1⟩, ⟨759, 763, 128, 22, 5, 1⟩,
   ⟨763, 767, 128, 22, 5, 1⟩, ⟨767, 771, 128, 22, 5, 1⟩, ⟨771, 775, 128, 21, 5, 1⟩,
   ⟨775, 779, 128, 21, 5, 1⟩, ⟨779, 783, 128, 21, 5, 1⟩, ⟨783, 787, 128, 21, 5, 1⟩,
   ⟨787, 791, 128, 21, 5, 1⟩, ⟨791, 795, 128, 21, 5, 1⟩, ⟨795, 799, 128, 21, 5, 1⟩,
   ⟨799, 803, 128, 21, 5, 1⟩, ⟨803, 807, 128, 21, 5, 1⟩, ⟨807, 811, 128, 21, 5, 1⟩,
   ⟨811, 815, 128, 21, 5, 1⟩, ⟨815, 819, 128, 21, 5, 1⟩, ⟨819, 823, 128, 21, 5, 1⟩,
   ⟨823, 827, 128, 21, 5, 1⟩, ⟨827, 831, 128, 21, 5, 1⟩, ⟨831, 835, 128, 21, 5, 1⟩,
   ⟨835, 839, 128, 21, 5, 1⟩, ⟨839, 843, 128, 21, 5, 1⟩, ⟨843, 847, 128, 21, 5, 1⟩,
   ⟨847, 851, 128, 21, 5, 1⟩, ⟨851, 855, 128, 21, 5, 1⟩, ⟨855, 859, 128, 21, 5, 1⟩,
   ⟨859, 863, 128, 21, 5, 1⟩, ⟨863, 867, 128, 21, 5, 1⟩, ⟨867, 871, 128, 21, 5, 1⟩,
   ⟨871, 875, 128, 21, 6, 1⟩, ⟨875, 879, 128, 21, 6, 1⟩, ⟨879, 883, 128, 21, 6, 1⟩,
   ⟨883, 887, 128, 21, 6, 1⟩, ⟨887, 891, 128, 21, 6, 1⟩, ⟨891, 895, 128, 21, 6, 1⟩]
def pcp100_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨895, 899, 128, 21, 6, 1⟩, ⟨899, 903, 128, 21, 6, 1⟩, ⟨903, 907, 128, 21, 6, 1⟩,
   ⟨907, 911, 128, 21, 6, 1⟩, ⟨911, 915, 128, 21, 6, 1⟩, ⟨915, 919, 128, 21, 7, 1⟩,
   ⟨919, 923, 128, 21, 7, 1⟩, ⟨923, 927, 128, 21, 6, 2⟩, ⟨927, 931, 128, 21, 6, 2⟩,
   ⟨931, 935, 128, 21, 6, 2⟩, ⟨935, 939, 128, 21, 6, 2⟩, ⟨939, 943, 128, 21, 6, 2⟩,
   ⟨943, 947, 128, 21, 6, 2⟩, ⟨947, 951, 128, 21, 6, 2⟩, ⟨951, 955, 128, 21, 6, 2⟩,
   ⟨955, 959, 128, 21, 6, 2⟩, ⟨959, 963, 128, 21, 7, 1⟩, ⟨963, 967, 128, 21, 6, 1⟩,
   ⟨967, 971, 128, 21, 6, 1⟩, ⟨971, 975, 128, 21, 6, 1⟩, ⟨975, 979, 128, 21, 6, 1⟩,
   ⟨979, 983, 128, 21, 6, 1⟩, ⟨983, 987, 128, 21, 6, 1⟩, ⟨987, 991, 128, 21, 6, 1⟩,
   ⟨991, 995, 128, 21, 6, 1⟩, ⟨995, 999, 128, 21, 6, 1⟩, ⟨999, 1003, 128, 21, 6, 1⟩,
   ⟨1003, 1007, 128, 21, 6, 1⟩, ⟨1007, 1011, 128, 21, 6, 1⟩, ⟨1011, 1015, 128, 21, 5, 1⟩,
   ⟨1015, 1019, 128, 21, 5, 1⟩, ⟨1019, 1023, 128, 21, 5, 1⟩, ⟨1023, 1027, 128, 21, 5, 1⟩,
   ⟨1027, 1031, 128, 20, 5, 1⟩, ⟨1031, 1035, 128, 20, 5, 1⟩, ⟨1035, 1039, 128, 20, 5, 1⟩,
   ⟨1039, 1043, 128, 20, 5, 1⟩, ⟨1043, 1047, 128, 20, 5, 1⟩, ⟨1047, 1051, 128, 20, 5, 1⟩,
   ⟨1051, 1055, 128, 20, 5, 1⟩, ⟨1055, 1059, 128, 20, 5, 1⟩, ⟨1059, 1063, 128, 20, 5, 1⟩,
   ⟨1063, 1067, 128, 20, 5, 1⟩, ⟨1067, 1071, 128, 20, 5, 1⟩, ⟨1071, 1075, 128, 20, 5, 1⟩,
   ⟨1075, 1079, 128, 20, 5, 1⟩, ⟨1079, 1083, 128, 20, 5, 1⟩, ⟨1083, 1087, 128, 20, 5, 1⟩,
   ⟨1087, 1091, 128, 20, 5, 1⟩, ⟨1091, 1095, 128, 20, 5, 1⟩, ⟨1095, 1099, 128, 20, 5, 1⟩,
   ⟨1099, 1103, 128, 20, 5, 1⟩, ⟨1103, 1107, 128, 20, 5, 1⟩, ⟨1107, 1111, 128, 20, 5, 1⟩,
   ⟨1111, 1115, 128, 20, 5, 1⟩, ⟨1115, 1119, 128, 20, 5, 1⟩, ⟨1119, 1123, 128, 20, 5, 1⟩,
   ⟨1123, 1127, 128, 20, 5, 1⟩, ⟨1127, 1131, 128, 20, 5, 1⟩, ⟨1131, 1135, 128, 20, 5, 1⟩]
def pcp100_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨1135, 1139, 128, 20, 5, 1⟩, ⟨1139, 1143, 128, 20, 5, 1⟩, ⟨1143, 1147, 128, 20, 5, 1⟩,
   ⟨1147, 1151, 128, 20, 5, 1⟩, ⟨1151, 1155, 128, 20, 5, 1⟩, ⟨1155, 1159, 128, 20, 5, 1⟩,
   ⟨1159, 1163, 128, 20, 5, 1⟩, ⟨1163, 1167, 128, 20, 5, 1⟩, ⟨1167, 1171, 128, 20, 5, 1⟩,
   ⟨1171, 1175, 128, 20, 5, 1⟩, ⟨1175, 1179, 128, 20, 5, 1⟩, ⟨1179, 1183, 128, 20, 5, 1⟩,
   ⟨1183, 1187, 128, 20, 5, 1⟩, ⟨1187, 1191, 128, 20, 5, 1⟩, ⟨1191, 1195, 128, 20, 5, 1⟩,
   ⟨1195, 1199, 128, 20, 5, 1⟩, ⟨1199, 1203, 128, 20, 5, 1⟩, ⟨1203, 1207, 128, 20, 5, 1⟩,
   ⟨1207, 1211, 128, 20, 5, 1⟩, ⟨1211, 1215, 128, 20, 5, 1⟩, ⟨1215, 1219, 128, 20, 5, 1⟩,
   ⟨1219, 1223, 128, 20, 5, 1⟩, ⟨1223, 1227, 128, 20, 5, 1⟩, ⟨1227, 1231, 128, 20, 5, 1⟩,
   ⟨1231, 1235, 128, 20, 5, 1⟩, ⟨1235, 1239, 128, 20, 5, 1⟩, ⟨1239, 1243, 128, 20, 5, 1⟩,
   ⟨1243, 1247, 128, 20, 5, 1⟩, ⟨1247, 1251, 128, 20, 5, 1⟩, ⟨1251, 1255, 128, 20, 5, 1⟩,
   ⟨1255, 1259, 128, 20, 5, 1⟩, ⟨1259, 1263, 128, 20, 5, 1⟩, ⟨1263, 1267, 128, 20, 5, 1⟩,
   ⟨1267, 1271, 128, 20, 5, 1⟩, ⟨1271, 1275, 128, 20, 5, 1⟩, ⟨1275, 1279, 128, 20, 5, 1⟩,
   ⟨1279, 1283, 128, 20, 5, 1⟩, ⟨1283, 1287, 128, 19, 5, 1⟩, ⟨1287, 1291, 128, 19, 5, 1⟩,
   ⟨1291, 1295, 128, 19, 5, 1⟩, ⟨1295, 1299, 128, 19, 5, 1⟩, ⟨1299, 1303, 128, 19, 5, 1⟩,
   ⟨1303, 1307, 128, 19, 5, 1⟩, ⟨1307, 1311, 128, 19, 5, 1⟩, ⟨1311, 1315, 128, 19, 5, 1⟩,
   ⟨1315, 1319, 128, 19, 5, 1⟩, ⟨1319, 1327, 128, 19, 6, 2⟩, ⟨1327, 1335, 128, 19, 6, 1⟩,
   ⟨1335, 1343, 128, 19, 5, 1⟩, ⟨1343, 1351, 128, 19, 5, 1⟩, ⟨1351, 1359, 128, 19, 5, 1⟩,
   ⟨1359, 1367, 128, 19, 5, 1⟩, ⟨1367, 1375, 128, 19, 5, 1⟩, ⟨1375, 1383, 128, 19, 5, 1⟩,
   ⟨1383, 1391, 128, 19, 5, 1⟩, ⟨1391, 1399, 128, 19, 4, 1⟩, ⟨1399, 1407, 128, 19, 4, 1⟩,
   ⟨1407, 1415, 128, 19, 4, 1⟩, ⟨1415, 1423, 128, 19, 4, 1⟩, ⟨1423, 1431, 128, 19, 4, 1⟩]
def pcp100_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨1431, 1439, 128, 19, 4, 1⟩, ⟨1439, 1447, 128, 19, 4, 1⟩, ⟨1447, 1455, 128, 19, 4, 1⟩,
   ⟨1455, 1463, 128, 19, 4, 1⟩, ⟨1463, 1471, 128, 19, 4, 1⟩, ⟨1471, 1487, 128, 19, 5, 1⟩,
   ⟨1487, 1503, 128, 19, 5, 1⟩, ⟨1503, 1519, 128, 19, 4, 1⟩, ⟨1519, 1535, 128, 19, 4, 1⟩,
   ⟨1535, 1551, 128, 19, 4, 1⟩, ⟨1551, 1567, 128, 18, 4, 1⟩, ⟨1567, 1583, 128, 18, 4, 1⟩,
   ⟨1583, 1599, 128, 18, 4, 1⟩, ⟨1599, 1615, 128, 18, 4, 1⟩, ⟨1615, 1631, 128, 18, 4, 1⟩,
   ⟨1631, 1647, 128, 18, 4, 1⟩, ⟨1647, 1663, 128, 18, 4, 1⟩, ⟨1663, 1679, 128, 18, 4, 1⟩,
   ⟨1679, 1695, 128, 18, 4, 1⟩, ⟨1695, 1711, 128, 18, 4, 1⟩, ⟨1711, 1727, 128, 18, 3, 1⟩,
   ⟨1727, 1743, 128, 18, 3, 1⟩, ⟨1743, 1759, 128, 18, 3, 1⟩, ⟨1759, 1775, 128, 18, 3, 1⟩,
   ⟨1775, 1807, 128, 18, 5, 1⟩, ⟨1807, 1839, 128, 17, 4, 1⟩, ⟨1839, 1871, 128, 17, 4, 1⟩,
   ⟨1871, 1903, 128, 17, 4, 1⟩, ⟨1903, 1935, 128, 17, 4, 1⟩, ⟨1935, 1967, 128, 17, 4, 1⟩,
   ⟨1967, 1999, 128, 17, 3, 1⟩, ⟨1999, 2031, 128, 17, 3, 1⟩, ⟨2031, 2063, 128, 17, 3, 1⟩,
   ⟨2063, 2095, 128, 16, 3, 1⟩, ⟨2095, 2127, 128, 16, 3, 1⟩, ⟨2127, 2159, 128, 16, 3, 1⟩,
   ⟨2159, 2191, 128, 16, 3, 1⟩, ⟨2191, 2223, 128, 16, 3, 1⟩, ⟨2223, 2255, 128, 16, 3, 1⟩,
   ⟨2255, 2287, 128, 16, 3, 1⟩, ⟨2287, 2319, 128, 16, 3, 1⟩, ⟨2319, 2351, 128, 15, 3, 1⟩,
   ⟨2351, 2383, 128, 15, 3, 1⟩, ⟨2383, 2447, 128, 15, 4, 1⟩, ⟨2447, 2511, 128, 15, 4, 1⟩,
   ⟨2511, 2575, 128, 15, 3, 1⟩, ⟨2575, 2639, 128, 14, 3, 1⟩, ⟨2639, 2703, 128, 14, 3, 1⟩,
   ⟨2703, 2767, 128, 14, 3, 1⟩, ⟨2767, 2831, 128, 14, 3, 1⟩, ⟨2831, 2895, 128, 13, 3, 1⟩,
   ⟨2895, 2959, 128, 13, 3, 1⟩, ⟨2959, 3023, 128, 13, 3, 1⟩, ⟨3023, 3087, 128, 13, 3, 1⟩,
   ⟨3087, 3151, 128, 12, 3, 1⟩, ⟨3151, 3215, 128, 12, 3, 1⟩, ⟨3215, 3279, 128, 12, 3, 1⟩,
   ⟨3279, 3343, 128, 12, 3, 1⟩, ⟨3343, 3407, 128, 11, 3, 1⟩, ⟨3407, 3471, 128, 11, 3, 1⟩]
def pcp100_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨3471, 3535, 128, 11, 3, 1⟩, ⟨3535, 3599, 128, 11, 3, 1⟩, ⟨3599, 3663, 128, 10, 2, 1⟩,
   ⟨3663, 3791, 128, 10, 4, 1⟩, ⟨3791, 3919, 128, 10, 3, 1⟩, ⟨3919, 4047, 128, 9, 3, 1⟩,
   ⟨4047, 4175, 128, 9, 3, 1⟩, ⟨4175, 4303, 128, 8, 3, 1⟩, ⟨4303, 4431, 128, 8, 3, 1⟩,
   ⟨4431, 4559, 128, 7, 3, 1⟩, ⟨4559, 4687, 128, 7, 3, 1⟩, ⟨4687, 4815, 128, 6, 3, 1⟩,
   ⟨4815, 4943, 128, 6, 3, 1⟩, ⟨4943, 5071, 128, 5, 3, 1⟩, ⟨5071, 5199, 128, 5, 3, 1⟩,
   ⟨5199, 5327, 128, 4, 3, 1⟩, ⟨5327, 5455, 128, 4, 2, 1⟩, ⟨5455, 5583, 128, 3, 2, 1⟩,
   ⟨5583, 5711, 128, 3, 2, 1⟩, ⟨5711, 5839, 128, 2, 2, 0⟩, ⟨5839, 5967, 128, 2, 2, 0⟩,
   ⟨5967, 6144, 128, 1, 1, 1⟩]
def pcp100_ev4_s1_boxes : List EvenFastBox :=
  pcp100_ev4_s1_boxes_c0 ++ pcp100_ev4_s1_boxes_c1 ++ pcp100_ev4_s1_boxes_c2 ++
  pcp100_ev4_s1_boxes_c3 ++ pcp100_ev4_s1_boxes_c4
private theorem pcp100_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      895 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      1383 256 (pcp100_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_59 <|
  hr
private theorem pcp100_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      1135 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      895 128 (pcp100_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_119 <|
  hr
private theorem pcp100_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      1431 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      1135 128 (pcp100_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_179 <|
  hr
private theorem pcp100_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      3471 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      1431 128 (pcp100_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_239 <|
  hr
private theorem pcp100_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      3471 128 pcp100_ev4_s1_boxes_c4 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp100_ev4_s1_261 <|
  checkEvenSegFast_nil (by decide)
theorem pcp100_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp100_m11 pcp100_m12 pcp100_m22
      pcp100_m11Col pcp100_m12Col pcp100_m22Col
      pcp100_hsI pcp100_hσI pcp100_heI
      4 48 1 6144 128
      1383 256 pcp100_ev4_s1_boxes = true :=
  pcp100_ev4_s1_ok_s0 <|
  pcp100_ev4_s1_ok_s1 <|
  pcp100_ev4_s1_ok_s2 <|
  pcp100_ev4_s1_ok_s3 <|
  pcp100_ev4_s1_ok_last

theorem pcp100_ev4_s1 :
    OnRect 1024 1027 2580 2600 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 4
        1383 256 6144 128) :=
  pcp100_evenSeg 4 1383 256 (by decide) 6144 128 (by decide)
    pcp100_ev4_s1_boxes rfl pcp100_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
