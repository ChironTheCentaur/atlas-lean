/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP039Core

/-!
# Parent Even Continuum Chunk 2 for `[1021/2000,64/125]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp039_ev4_s0_0 :
    pcp039_evBoxOk 4
      ⟨321, 322, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_1 :
    pcp039_evBoxOk 4
      ⟨161, 162, 32, 22, 6, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_2 :
    pcp039_evBoxOk 4
      ⟨162, 163, 32, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_3 :
    pcp039_evBoxOk 4
      ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_4 :
    pcp039_evBoxOk 4
      ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_5 :
    pcp039_evBoxOk 4
      ⟨328, 329, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_6 :
    pcp039_evBoxOk 4
      ⟨329, 330, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_7 :
    pcp039_evBoxOk 4
      ⟨660, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_8 :
    pcp039_evBoxOk 4
      ⟨661, 662, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_9 :
    pcp039_evBoxOk 4
      ⟨662, 663, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_10 :
    pcp039_evBoxOk 4
      ⟨663, 664, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s0_11 :
    pcp039_evBoxOk 4
      ⟨1328, 1329, 256, 26, 9, 2⟩ = true := by
  decide +kernel
def pcp039_ev4_s0_boxes : List EvenFastBox :=
  [⟨321, 322, 64, 22, 6, 1⟩, ⟨161, 162, 32, 22, 6, 2⟩, ⟨162, 163, 32, 22, 7, 2⟩,
   ⟨326, 327, 64, 22, 6, 1⟩, ⟨327, 328, 64, 22, 6, 1⟩, ⟨328, 329, 64, 22, 7, 1⟩,
   ⟨329, 330, 64, 22, 7, 2⟩, ⟨660, 661, 128, 22, 7, 1⟩, ⟨661, 662, 128, 22, 7, 1⟩,
   ⟨662, 663, 128, 22, 7, 2⟩, ⟨663, 664, 128, 22, 8, 2⟩, ⟨1328, 1329, 256, 26, 9, 2⟩]
theorem pcp039_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 1329 256 321 64 pcp039_ev4_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp039_ev4_s0 :
    OnRect 1021 1024 2480 2500 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 4
        321 64 1329 256) :=
  pcp039_evenSeg 4 321 64 (by decide) 1329 256 (by decide)
    pcp039_ev4_s0_boxes rfl pcp039_ev4_s0_ok

theorem pcp039_ev4_s1_0 :
    pcp039_evBoxOk 4
      ⟨1353, 1354, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_1 :
    pcp039_evBoxOk 4
      ⟨677, 678, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_2 :
    pcp039_evBoxOk 4
      ⟨678, 679, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_3 :
    pcp039_evBoxOk 4
      ⟨679, 680, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_4 :
    pcp039_evBoxOk 4
      ⟨680, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_5 :
    pcp039_evBoxOk 4
      ⟨681, 683, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_6 :
    pcp039_evBoxOk 4
      ⟨683, 685, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_7 :
    pcp039_evBoxOk 4
      ⟨685, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_8 :
    pcp039_evBoxOk 4
      ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_9 :
    pcp039_evBoxOk 4
      ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_10 :
    pcp039_evBoxOk 4
      ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_11 :
    pcp039_evBoxOk 4
      ⟨693, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_12 :
    pcp039_evBoxOk 4
      ⟨695, 699, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_13 :
    pcp039_evBoxOk 4
      ⟨699, 703, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_14 :
    pcp039_evBoxOk 4
      ⟨703, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_15 :
    pcp039_evBoxOk 4
      ⟨707, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_16 :
    pcp039_evBoxOk 4
      ⟨711, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_17 :
    pcp039_evBoxOk 4
      ⟨715, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_18 :
    pcp039_evBoxOk 4
      ⟨719, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_19 :
    pcp039_evBoxOk 4
      ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_20 :
    pcp039_evBoxOk 4
      ⟨727, 731, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_21 :
    pcp039_evBoxOk 4
      ⟨731, 735, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_22 :
    pcp039_evBoxOk 4
      ⟨735, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_23 :
    pcp039_evBoxOk 4
      ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_24 :
    pcp039_evBoxOk 4
      ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_25 :
    pcp039_evBoxOk 4
      ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_26 :
    pcp039_evBoxOk 4
      ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_27 :
    pcp039_evBoxOk 4
      ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_28 :
    pcp039_evBoxOk 4
      ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_29 :
    pcp039_evBoxOk 4
      ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_30 :
    pcp039_evBoxOk 4
      ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_31 :
    pcp039_evBoxOk 4
      ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_32 :
    pcp039_evBoxOk 4
      ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_33 :
    pcp039_evBoxOk 4
      ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_34 :
    pcp039_evBoxOk 4
      ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_35 :
    pcp039_evBoxOk 4
      ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_36 :
    pcp039_evBoxOk 4
      ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_37 :
    pcp039_evBoxOk 4
      ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_38 :
    pcp039_evBoxOk 4
      ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_39 :
    pcp039_evBoxOk 4
      ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_40 :
    pcp039_evBoxOk 4
      ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_41 :
    pcp039_evBoxOk 4
      ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_42 :
    pcp039_evBoxOk 4
      ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_43 :
    pcp039_evBoxOk 4
      ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_44 :
    pcp039_evBoxOk 4
      ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_45 :
    pcp039_evBoxOk 4
      ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_46 :
    pcp039_evBoxOk 4
      ⟨831, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_47 :
    pcp039_evBoxOk 4
      ⟨835, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_48 :
    pcp039_evBoxOk 4
      ⟨839, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_49 :
    pcp039_evBoxOk 4
      ⟨843, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_50 :
    pcp039_evBoxOk 4
      ⟨847, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_51 :
    pcp039_evBoxOk 4
      ⟨851, 855, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_52 :
    pcp039_evBoxOk 4
      ⟨855, 859, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_53 :
    pcp039_evBoxOk 4
      ⟨859, 863, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_54 :
    pcp039_evBoxOk 4
      ⟨863, 867, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_55 :
    pcp039_evBoxOk 4
      ⟨867, 871, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_56 :
    pcp039_evBoxOk 4
      ⟨871, 875, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_57 :
    pcp039_evBoxOk 4
      ⟨875, 879, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_58 :
    pcp039_evBoxOk 4
      ⟨879, 883, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_59 :
    pcp039_evBoxOk 4
      ⟨883, 887, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_60 :
    pcp039_evBoxOk 4
      ⟨887, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_61 :
    pcp039_evBoxOk 4
      ⟨891, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_62 :
    pcp039_evBoxOk 4
      ⟨895, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_63 :
    pcp039_evBoxOk 4
      ⟨899, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_64 :
    pcp039_evBoxOk 4
      ⟨903, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_65 :
    pcp039_evBoxOk 4
      ⟨907, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_66 :
    pcp039_evBoxOk 4
      ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_67 :
    pcp039_evBoxOk 4
      ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_68 :
    pcp039_evBoxOk 4
      ⟨919, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_69 :
    pcp039_evBoxOk 4
      ⟨923, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_70 :
    pcp039_evBoxOk 4
      ⟨927, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_71 :
    pcp039_evBoxOk 4
      ⟨931, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_72 :
    pcp039_evBoxOk 4
      ⟨935, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_73 :
    pcp039_evBoxOk 4
      ⟨939, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_74 :
    pcp039_evBoxOk 4
      ⟨943, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_75 :
    pcp039_evBoxOk 4
      ⟨947, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_76 :
    pcp039_evBoxOk 4
      ⟨951, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_77 :
    pcp039_evBoxOk 4
      ⟨955, 959, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_78 :
    pcp039_evBoxOk 4
      ⟨959, 963, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_79 :
    pcp039_evBoxOk 4
      ⟨963, 967, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_80 :
    pcp039_evBoxOk 4
      ⟨967, 971, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_81 :
    pcp039_evBoxOk 4
      ⟨971, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_82 :
    pcp039_evBoxOk 4
      ⟨975, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_83 :
    pcp039_evBoxOk 4
      ⟨979, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_84 :
    pcp039_evBoxOk 4
      ⟨983, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_85 :
    pcp039_evBoxOk 4
      ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_86 :
    pcp039_evBoxOk 4
      ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_87 :
    pcp039_evBoxOk 4
      ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_88 :
    pcp039_evBoxOk 4
      ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_89 :
    pcp039_evBoxOk 4
      ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_90 :
    pcp039_evBoxOk 4
      ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_91 :
    pcp039_evBoxOk 4
      ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_92 :
    pcp039_evBoxOk 4
      ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_93 :
    pcp039_evBoxOk 4
      ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_94 :
    pcp039_evBoxOk 4
      ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_95 :
    pcp039_evBoxOk 4
      ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_96 :
    pcp039_evBoxOk 4
      ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_97 :
    pcp039_evBoxOk 4
      ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_98 :
    pcp039_evBoxOk 4
      ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_99 :
    pcp039_evBoxOk 4
      ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_100 :
    pcp039_evBoxOk 4
      ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_101 :
    pcp039_evBoxOk 4
      ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_102 :
    pcp039_evBoxOk 4
      ⟨1055, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_103 :
    pcp039_evBoxOk 4
      ⟨1059, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_104 :
    pcp039_evBoxOk 4
      ⟨1063, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_105 :
    pcp039_evBoxOk 4
      ⟨1067, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_106 :
    pcp039_evBoxOk 4
      ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_107 :
    pcp039_evBoxOk 4
      ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_108 :
    pcp039_evBoxOk 4
      ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_109 :
    pcp039_evBoxOk 4
      ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_110 :
    pcp039_evBoxOk 4
      ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_111 :
    pcp039_evBoxOk 4
      ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_112 :
    pcp039_evBoxOk 4
      ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_113 :
    pcp039_evBoxOk 4
      ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_114 :
    pcp039_evBoxOk 4
      ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_115 :
    pcp039_evBoxOk 4
      ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_116 :
    pcp039_evBoxOk 4
      ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_117 :
    pcp039_evBoxOk 4
      ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_118 :
    pcp039_evBoxOk 4
      ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_119 :
    pcp039_evBoxOk 4
      ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_120 :
    pcp039_evBoxOk 4
      ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_121 :
    pcp039_evBoxOk 4
      ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_122 :
    pcp039_evBoxOk 4
      ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_123 :
    pcp039_evBoxOk 4
      ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_124 :
    pcp039_evBoxOk 4
      ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_125 :
    pcp039_evBoxOk 4
      ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_126 :
    pcp039_evBoxOk 4
      ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_127 :
    pcp039_evBoxOk 4
      ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_128 :
    pcp039_evBoxOk 4
      ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_129 :
    pcp039_evBoxOk 4
      ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_130 :
    pcp039_evBoxOk 4
      ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_131 :
    pcp039_evBoxOk 4
      ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_132 :
    pcp039_evBoxOk 4
      ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_133 :
    pcp039_evBoxOk 4
      ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_134 :
    pcp039_evBoxOk 4
      ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_135 :
    pcp039_evBoxOk 4
      ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_136 :
    pcp039_evBoxOk 4
      ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_137 :
    pcp039_evBoxOk 4
      ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_138 :
    pcp039_evBoxOk 4
      ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_139 :
    pcp039_evBoxOk 4
      ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_140 :
    pcp039_evBoxOk 4
      ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_141 :
    pcp039_evBoxOk 4
      ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_142 :
    pcp039_evBoxOk 4
      ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_143 :
    pcp039_evBoxOk 4
      ⟨1219, 1227, 128, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_144 :
    pcp039_evBoxOk 4
      ⟨1227, 1235, 128, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_145 :
    pcp039_evBoxOk 4
      ⟨1235, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_146 :
    pcp039_evBoxOk 4
      ⟨1243, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_147 :
    pcp039_evBoxOk 4
      ⟨1251, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_148 :
    pcp039_evBoxOk 4
      ⟨1259, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_149 :
    pcp039_evBoxOk 4
      ⟨1267, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_150 :
    pcp039_evBoxOk 4
      ⟨1275, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_151 :
    pcp039_evBoxOk 4
      ⟨1283, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_152 :
    pcp039_evBoxOk 4
      ⟨1291, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_153 :
    pcp039_evBoxOk 4
      ⟨1299, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_154 :
    pcp039_evBoxOk 4
      ⟨1307, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_155 :
    pcp039_evBoxOk 4
      ⟨1315, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_156 :
    pcp039_evBoxOk 4
      ⟨1323, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_157 :
    pcp039_evBoxOk 4
      ⟨1331, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_158 :
    pcp039_evBoxOk 4
      ⟨1339, 1347, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_159 :
    pcp039_evBoxOk 4
      ⟨1347, 1355, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_160 :
    pcp039_evBoxOk 4
      ⟨1355, 1363, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_161 :
    pcp039_evBoxOk 4
      ⟨1363, 1371, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_162 :
    pcp039_evBoxOk 4
      ⟨1371, 1379, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_163 :
    pcp039_evBoxOk 4
      ⟨1379, 1387, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_164 :
    pcp039_evBoxOk 4
      ⟨1387, 1395, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_165 :
    pcp039_evBoxOk 4
      ⟨1395, 1403, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_166 :
    pcp039_evBoxOk 4
      ⟨1403, 1411, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_167 :
    pcp039_evBoxOk 4
      ⟨1411, 1419, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_168 :
    pcp039_evBoxOk 4
      ⟨1419, 1427, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_169 :
    pcp039_evBoxOk 4
      ⟨1427, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_170 :
    pcp039_evBoxOk 4
      ⟨1443, 1459, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_171 :
    pcp039_evBoxOk 4
      ⟨1459, 1475, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_172 :
    pcp039_evBoxOk 4
      ⟨1475, 1491, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_173 :
    pcp039_evBoxOk 4
      ⟨1491, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_174 :
    pcp039_evBoxOk 4
      ⟨1507, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_175 :
    pcp039_evBoxOk 4
      ⟨1523, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_176 :
    pcp039_evBoxOk 4
      ⟨1539, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_177 :
    pcp039_evBoxOk 4
      ⟨1555, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_178 :
    pcp039_evBoxOk 4
      ⟨1571, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_179 :
    pcp039_evBoxOk 4
      ⟨1587, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_180 :
    pcp039_evBoxOk 4
      ⟨1603, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_181 :
    pcp039_evBoxOk 4
      ⟨1619, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_182 :
    pcp039_evBoxOk 4
      ⟨1635, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_183 :
    pcp039_evBoxOk 4
      ⟨1651, 1667, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_184 :
    pcp039_evBoxOk 4
      ⟨1667, 1683, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_185 :
    pcp039_evBoxOk 4
      ⟨1683, 1699, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_186 :
    pcp039_evBoxOk 4
      ⟨1699, 1715, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_187 :
    pcp039_evBoxOk 4
      ⟨1715, 1747, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_188 :
    pcp039_evBoxOk 4
      ⟨1747, 1779, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_189 :
    pcp039_evBoxOk 4
      ⟨1779, 1811, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_190 :
    pcp039_evBoxOk 4
      ⟨1811, 1843, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_191 :
    pcp039_evBoxOk 4
      ⟨1843, 1875, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_192 :
    pcp039_evBoxOk 4
      ⟨1875, 1907, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_193 :
    pcp039_evBoxOk 4
      ⟨1907, 1939, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_194 :
    pcp039_evBoxOk 4
      ⟨1939, 1971, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_195 :
    pcp039_evBoxOk 4
      ⟨1971, 2003, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_196 :
    pcp039_evBoxOk 4
      ⟨2003, 2035, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_197 :
    pcp039_evBoxOk 4
      ⟨2035, 2067, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_198 :
    pcp039_evBoxOk 4
      ⟨2067, 2099, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_199 :
    pcp039_evBoxOk 4
      ⟨2099, 2131, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_200 :
    pcp039_evBoxOk 4
      ⟨2131, 2163, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_201 :
    pcp039_evBoxOk 4
      ⟨2163, 2195, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_202 :
    pcp039_evBoxOk 4
      ⟨2195, 2227, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_203 :
    pcp039_evBoxOk 4
      ⟨2227, 2259, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_204 :
    pcp039_evBoxOk 4
      ⟨2259, 2323, 128, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_205 :
    pcp039_evBoxOk 4
      ⟨2323, 2387, 128, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_206 :
    pcp039_evBoxOk 4
      ⟨2387, 2451, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_207 :
    pcp039_evBoxOk 4
      ⟨2451, 2515, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_208 :
    pcp039_evBoxOk 4
      ⟨2515, 2579, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_209 :
    pcp039_evBoxOk 4
      ⟨2579, 2643, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_210 :
    pcp039_evBoxOk 4
      ⟨2643, 2707, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_211 :
    pcp039_evBoxOk 4
      ⟨2707, 2771, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_212 :
    pcp039_evBoxOk 4
      ⟨2771, 2835, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_213 :
    pcp039_evBoxOk 4
      ⟨2835, 2899, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_214 :
    pcp039_evBoxOk 4
      ⟨2899, 2963, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_215 :
    pcp039_evBoxOk 4
      ⟨2963, 3027, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_216 :
    pcp039_evBoxOk 4
      ⟨3027, 3091, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_217 :
    pcp039_evBoxOk 4
      ⟨3091, 3155, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_218 :
    pcp039_evBoxOk 4
      ⟨3155, 3219, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_219 :
    pcp039_evBoxOk 4
      ⟨3219, 3283, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_220 :
    pcp039_evBoxOk 4
      ⟨3283, 3347, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_221 :
    pcp039_evBoxOk 4
      ⟨3347, 3411, 128, 11, 2, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_222 :
    pcp039_evBoxOk 4
      ⟨3411, 3539, 128, 11, 5, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_223 :
    pcp039_evBoxOk 4
      ⟨3539, 3667, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_224 :
    pcp039_evBoxOk 4
      ⟨3667, 3795, 128, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_225 :
    pcp039_evBoxOk 4
      ⟨3795, 3923, 128, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_226 :
    pcp039_evBoxOk 4
      ⟨3923, 4051, 128, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_227 :
    pcp039_evBoxOk 4
      ⟨4051, 4179, 128, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_228 :
    pcp039_evBoxOk 4
      ⟨4179, 4307, 128, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_229 :
    pcp039_evBoxOk 4
      ⟨4307, 4435, 128, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_230 :
    pcp039_evBoxOk 4
      ⟨4435, 4563, 128, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_231 :
    pcp039_evBoxOk 4
      ⟨4563, 4691, 128, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_232 :
    pcp039_evBoxOk 4
      ⟨4691, 4819, 128, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_233 :
    pcp039_evBoxOk 4
      ⟨4819, 4947, 128, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_234 :
    pcp039_evBoxOk 4
      ⟨4947, 5075, 128, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_235 :
    pcp039_evBoxOk 4
      ⟨5075, 5203, 128, 5, 2, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_236 :
    pcp039_evBoxOk 4
      ⟨5203, 5331, 128, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_237 :
    pcp039_evBoxOk 4
      ⟨5331, 5459, 128, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_238 :
    pcp039_evBoxOk 4
      ⟨5459, 5587, 128, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_239 :
    pcp039_evBoxOk 4
      ⟨5587, 5715, 128, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_240 :
    pcp039_evBoxOk 4
      ⟨5715, 5843, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_241 :
    pcp039_evBoxOk 4
      ⟨5843, 6099, 128, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp039_ev4_s1_242 :
    pcp039_evBoxOk 4
      ⟨6099, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp039_ev4_s1_boxes_c0 : List EvenFastBox :=
  [⟨1353, 1354, 256, 26, 8, 2⟩, ⟨677, 678, 128, 22, 8, 2⟩, ⟨678, 679, 128, 22, 7, 2⟩,
   ⟨679, 680, 128, 22, 8, 1⟩, ⟨680, 681, 128, 22, 7, 1⟩, ⟨681, 683, 128, 22, 7, 2⟩,
   ⟨683, 685, 128, 22, 8, 1⟩, ⟨685, 687, 128, 22, 7, 1⟩, ⟨687, 689, 128, 22, 6, 1⟩,
   ⟨689, 691, 128, 22, 6, 1⟩, ⟨691, 693, 128, 22, 6, 1⟩, ⟨693, 695, 128, 22, 6, 1⟩,
   ⟨695, 699, 128, 22, 7, 2⟩, ⟨699, 703, 128, 22, 7, 1⟩, ⟨703, 707, 128, 22, 6, 1⟩,
   ⟨707, 711, 128, 22, 6, 1⟩, ⟨711, 715, 128, 22, 6, 1⟩, ⟨715, 719, 128, 22, 6, 1⟩,
   ⟨719, 723, 128, 22, 6, 1⟩, ⟨723, 727, 128, 22, 6, 1⟩, ⟨727, 731, 128, 22, 5, 1⟩,
   ⟨731, 735, 128, 22, 5, 1⟩, ⟨735, 739, 128, 22, 5, 1⟩, ⟨739, 743, 128, 22, 5, 1⟩,
   ⟨743, 747, 128, 22, 5, 1⟩, ⟨747, 751, 128, 22, 5, 1⟩, ⟨751, 755, 128, 22, 5, 1⟩,
   ⟨755, 759, 128, 22, 5, 1⟩, ⟨759, 763, 128, 22, 5, 1⟩, ⟨763, 767, 128, 22, 5, 1⟩,
   ⟨767, 771, 128, 22, 5, 1⟩, ⟨771, 775, 128, 21, 5, 1⟩, ⟨775, 779, 128, 21, 5, 1⟩,
   ⟨779, 783, 128, 21, 5, 1⟩, ⟨783, 787, 128, 21, 5, 1⟩, ⟨787, 791, 128, 21, 5, 1⟩,
   ⟨791, 795, 128, 21, 5, 1⟩, ⟨795, 799, 128, 21, 5, 1⟩, ⟨799, 803, 128, 21, 5, 1⟩,
   ⟨803, 807, 128, 21, 5, 1⟩, ⟨807, 811, 128, 21, 5, 1⟩, ⟨811, 815, 128, 21, 5, 1⟩,
   ⟨815, 819, 128, 21, 5, 1⟩, ⟨819, 823, 128, 21, 5, 1⟩, ⟨823, 827, 128, 21, 5, 1⟩,
   ⟨827, 831, 128, 21, 5, 1⟩, ⟨831, 835, 128, 21, 5, 1⟩, ⟨835, 839, 128, 21, 5, 1⟩,
   ⟨839, 843, 128, 21, 5, 1⟩, ⟨843, 847, 128, 21, 5, 1⟩, ⟨847, 851, 128, 21, 5, 1⟩,
   ⟨851, 855, 128, 21, 5, 1⟩, ⟨855, 859, 128, 21, 5, 1⟩, ⟨859, 863, 128, 21, 5, 1⟩,
   ⟨863, 867, 128, 21, 5, 1⟩, ⟨867, 871, 128, 21, 5, 1⟩, ⟨871, 875, 128, 21, 5, 1⟩,
   ⟨875, 879, 128, 21, 5, 1⟩, ⟨879, 883, 128, 21, 5, 1⟩, ⟨883, 887, 128, 21, 5, 1⟩]
def pcp039_ev4_s1_boxes_c1 : List EvenFastBox :=
  [⟨887, 891, 128, 21, 6, 1⟩, ⟨891, 895, 128, 21, 6, 1⟩, ⟨895, 899, 128, 21, 6, 1⟩,
   ⟨899, 903, 128, 21, 6, 1⟩, ⟨903, 907, 128, 21, 6, 1⟩, ⟨907, 911, 128, 21, 6, 1⟩,
   ⟨911, 915, 128, 21, 6, 1⟩, ⟨915, 919, 128, 21, 6, 1⟩, ⟨919, 923, 128, 21, 6, 1⟩,
   ⟨923, 927, 128, 21, 6, 1⟩, ⟨927, 931, 128, 21, 6, 1⟩, ⟨931, 935, 128, 21, 6, 1⟩,
   ⟨935, 939, 128, 21, 6, 1⟩, ⟨939, 943, 128, 21, 6, 1⟩, ⟨943, 947, 128, 21, 6, 1⟩,
   ⟨947, 951, 128, 21, 6, 1⟩, ⟨951, 955, 128, 21, 5, 1⟩, ⟨955, 959, 128, 21, 5, 1⟩,
   ⟨959, 963, 128, 21, 5, 1⟩, ⟨963, 967, 128, 21, 5, 1⟩, ⟨967, 971, 128, 21, 5, 1⟩,
   ⟨971, 975, 128, 21, 5, 1⟩, ⟨975, 979, 128, 21, 5, 1⟩, ⟨979, 983, 128, 21, 5, 1⟩,
   ⟨983, 987, 128, 21, 5, 1⟩, ⟨987, 991, 128, 21, 5, 1⟩, ⟨991, 995, 128, 21, 5, 1⟩,
   ⟨995, 999, 128, 21, 5, 1⟩, ⟨999, 1003, 128, 21, 5, 1⟩, ⟨1003, 1007, 128, 21, 5, 1⟩,
   ⟨1007, 1011, 128, 21, 5, 1⟩, ⟨1011, 1015, 128, 21, 5, 1⟩, ⟨1015, 1019, 128, 21, 5, 1⟩,
   ⟨1019, 1023, 128, 21, 5, 1⟩, ⟨1023, 1027, 128, 21, 5, 1⟩, ⟨1027, 1031, 128, 20, 5, 1⟩,
   ⟨1031, 1035, 128, 20, 5, 1⟩, ⟨1035, 1039, 128, 20, 5, 1⟩, ⟨1039, 1043, 128, 20, 5, 1⟩,
   ⟨1043, 1047, 128, 20, 5, 1⟩, ⟨1047, 1051, 128, 20, 5, 1⟩, ⟨1051, 1055, 128, 20, 5, 1⟩,
   ⟨1055, 1059, 128, 20, 5, 1⟩, ⟨1059, 1063, 128, 20, 5, 1⟩, ⟨1063, 1067, 128, 20, 5, 1⟩,
   ⟨1067, 1071, 128, 20, 5, 1⟩, ⟨1071, 1075, 128, 20, 5, 1⟩, ⟨1075, 1079, 128, 20, 5, 1⟩,
   ⟨1079, 1083, 128, 20, 5, 1⟩, ⟨1083, 1087, 128, 20, 5, 1⟩, ⟨1087, 1091, 128, 20, 5, 1⟩,
   ⟨1091, 1095, 128, 20, 5, 1⟩, ⟨1095, 1099, 128, 20, 5, 1⟩, ⟨1099, 1103, 128, 20, 5, 1⟩,
   ⟨1103, 1107, 128, 20, 5, 1⟩, ⟨1107, 1111, 128, 20, 5, 1⟩, ⟨1111, 1115, 128, 20, 5, 1⟩,
   ⟨1115, 1119, 128, 20, 5, 1⟩, ⟨1119, 1123, 128, 20, 5, 1⟩, ⟨1123, 1127, 128, 20, 5, 1⟩]
def pcp039_ev4_s1_boxes_c2 : List EvenFastBox :=
  [⟨1127, 1131, 128, 20, 5, 1⟩, ⟨1131, 1135, 128, 20, 5, 1⟩, ⟨1135, 1139, 128, 20, 5, 1⟩,
   ⟨1139, 1143, 128, 20, 5, 1⟩, ⟨1143, 1147, 128, 20, 5, 1⟩, ⟨1147, 1151, 128, 20, 5, 1⟩,
   ⟨1151, 1155, 128, 20, 5, 1⟩, ⟨1155, 1159, 128, 20, 5, 1⟩, ⟨1159, 1163, 128, 20, 5, 1⟩,
   ⟨1163, 1167, 128, 20, 5, 1⟩, ⟨1167, 1171, 128, 20, 5, 1⟩, ⟨1171, 1175, 128, 20, 5, 1⟩,
   ⟨1175, 1179, 128, 20, 5, 1⟩, ⟨1179, 1183, 128, 20, 5, 1⟩, ⟨1183, 1187, 128, 20, 5, 1⟩,
   ⟨1187, 1191, 128, 20, 5, 1⟩, ⟨1191, 1195, 128, 20, 5, 1⟩, ⟨1195, 1199, 128, 20, 5, 1⟩,
   ⟨1199, 1203, 128, 20, 5, 1⟩, ⟨1203, 1207, 128, 20, 5, 1⟩, ⟨1207, 1211, 128, 20, 5, 1⟩,
   ⟨1211, 1215, 128, 20, 5, 1⟩, ⟨1215, 1219, 128, 20, 5, 1⟩, ⟨1219, 1227, 128, 20, 7, 2⟩,
   ⟨1227, 1235, 128, 20, 6, 2⟩, ⟨1235, 1243, 128, 20, 6, 1⟩, ⟨1243, 1251, 128, 20, 6, 1⟩,
   ⟨1251, 1259, 128, 20, 6, 1⟩, ⟨1259, 1267, 128, 20, 5, 1⟩, ⟨1267, 1275, 128, 20, 5, 1⟩,
   ⟨1275, 1283, 128, 20, 5, 1⟩, ⟨1283, 1291, 128, 19, 5, 1⟩, ⟨1291, 1299, 128, 19, 5, 1⟩,
   ⟨1299, 1307, 128, 19, 5, 1⟩, ⟨1307, 1315, 128, 19, 5, 1⟩, ⟨1315, 1323, 128, 19, 5, 1⟩,
   ⟨1323, 1331, 128, 19, 5, 1⟩, ⟨1331, 1339, 128, 19, 5, 1⟩, ⟨1339, 1347, 128, 19, 4, 1⟩,
   ⟨1347, 1355, 128, 19, 4, 1⟩, ⟨1355, 1363, 128, 19, 4, 1⟩, ⟨1363, 1371, 128, 19, 4, 1⟩,
   ⟨1371, 1379, 128, 19, 4, 1⟩, ⟨1379, 1387, 128, 19, 4, 1⟩, ⟨1387, 1395, 128, 19, 4, 1⟩,
   ⟨1395, 1403, 128, 19, 4, 1⟩, ⟨1403, 1411, 128, 19, 4, 1⟩, ⟨1411, 1419, 128, 19, 4, 1⟩,
   ⟨1419, 1427, 128, 19, 4, 1⟩, ⟨1427, 1443, 128, 19, 5, 1⟩, ⟨1443, 1459, 128, 19, 5, 1⟩,
   ⟨1459, 1475, 128, 19, 4, 1⟩, ⟨1475, 1491, 128, 19, 4, 1⟩, ⟨1491, 1507, 128, 19, 4, 1⟩,
   ⟨1507, 1523, 128, 19, 4, 1⟩, ⟨1523, 1539, 128, 19, 4, 1⟩, ⟨1539, 1555, 128, 18, 4, 1⟩,
   ⟨1555, 1571, 128, 18, 4, 1⟩, ⟨1571, 1587, 128, 18, 4, 1⟩, ⟨1587, 1603, 128, 18, 4, 1⟩]
def pcp039_ev4_s1_boxes_c3 : List EvenFastBox :=
  [⟨1603, 1619, 128, 18, 4, 1⟩, ⟨1619, 1635, 128, 18, 4, 1⟩, ⟨1635, 1651, 128, 18, 4, 1⟩,
   ⟨1651, 1667, 128, 18, 3, 1⟩, ⟨1667, 1683, 128, 18, 3, 1⟩, ⟨1683, 1699, 128, 18, 3, 1⟩,
   ⟨1699, 1715, 128, 18, 3, 1⟩, ⟨1715, 1747, 128, 18, 4, 1⟩, ⟨1747, 1779, 128, 18, 4, 1⟩,
   ⟨1779, 1811, 128, 18, 4, 1⟩, ⟨1811, 1843, 128, 17, 4, 1⟩, ⟨1843, 1875, 128, 17, 4, 1⟩,
   ⟨1875, 1907, 128, 17, 3, 1⟩, ⟨1907, 1939, 128, 17, 3, 1⟩, ⟨1939, 1971, 128, 17, 3, 1⟩,
   ⟨1971, 2003, 128, 17, 3, 1⟩, ⟨2003, 2035, 128, 17, 3, 1⟩, ⟨2035, 2067, 128, 17, 3, 1⟩,
   ⟨2067, 2099, 128, 16, 3, 1⟩, ⟨2099, 2131, 128, 16, 3, 1⟩, ⟨2131, 2163, 128, 16, 3, 1⟩,
   ⟨2163, 2195, 128, 16, 3, 1⟩, ⟨2195, 2227, 128, 16, 3, 1⟩, ⟨2227, 2259, 128, 16, 3, 1⟩,
   ⟨2259, 2323, 128, 16, 4, 1⟩, ⟨2323, 2387, 128, 15, 4, 1⟩, ⟨2387, 2451, 128, 15, 3, 1⟩,
   ⟨2451, 2515, 128, 15, 3, 1⟩, ⟨2515, 2579, 128, 15, 3, 1⟩, ⟨2579, 2643, 128, 14, 3, 1⟩,
   ⟨2643, 2707, 128, 14, 3, 1⟩, ⟨2707, 2771, 128, 14, 3, 1⟩, ⟨2771, 2835, 128, 14, 3, 1⟩,
   ⟨2835, 2899, 128, 13, 3, 1⟩, ⟨2899, 2963, 128, 13, 3, 1⟩, ⟨2963, 3027, 128, 13, 3, 1⟩,
   ⟨3027, 3091, 128, 13, 3, 1⟩, ⟨3091, 3155, 128, 12, 3, 1⟩, ⟨3155, 3219, 128, 12, 3, 1⟩,
   ⟨3219, 3283, 128, 12, 3, 1⟩, ⟨3283, 3347, 128, 12, 3, 1⟩, ⟨3347, 3411, 128, 11, 2, 1⟩,
   ⟨3411, 3539, 128, 11, 5, 1⟩, ⟨3539, 3667, 128, 11, 3, 1⟩, ⟨3667, 3795, 128, 10, 3, 1⟩,
   ⟨3795, 3923, 128, 10, 3, 1⟩, ⟨3923, 4051, 128, 9, 3, 1⟩, ⟨4051, 4179, 128, 9, 3, 1⟩,
   ⟨4179, 4307, 128, 8, 3, 1⟩, ⟨4307, 4435, 128, 8, 3, 1⟩, ⟨4435, 4563, 128, 7, 3, 1⟩,
   ⟨4563, 4691, 128, 7, 3, 1⟩, ⟨4691, 4819, 128, 6, 3, 1⟩, ⟨4819, 4947, 128, 6, 3, 1⟩,
   ⟨4947, 5075, 128, 5, 2, 1⟩, ⟨5075, 5203, 128, 5, 2, 1⟩, ⟨5203, 5331, 128, 4, 4, 0⟩,
   ⟨5331, 5459, 128, 4, 3, 0⟩, ⟨5459, 5587, 128, 3, 3, 0⟩, ⟨5587, 5715, 128, 3, 3, 0⟩]
def pcp039_ev4_s1_boxes_c4 : List EvenFastBox :=
  [⟨5715, 5843, 128, 2, 2, 0⟩, ⟨5843, 6099, 128, 2, 2, 1⟩, ⟨6099, 6144, 128, 1, 1, 0⟩]
def pcp039_ev4_s1_boxes : List EvenFastBox :=
  pcp039_ev4_s1_boxes_c0 ++ pcp039_ev4_s1_boxes_c1 ++ pcp039_ev4_s1_boxes_c2 ++
  pcp039_ev4_s1_boxes_c3 ++ pcp039_ev4_s1_boxes_c4
private theorem pcp039_ev4_s1_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      887 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      1353 256 (pcp039_ev4_s1_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_59 <|
  hr
private theorem pcp039_ev4_s1_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      1127 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      887 128 (pcp039_ev4_s1_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_119 <|
  hr
private theorem pcp039_ev4_s1_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      1603 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      1127 128 (pcp039_ev4_s1_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_179 <|
  hr
private theorem pcp039_ev4_s1_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      5715 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      1603 128 (pcp039_ev4_s1_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_239 <|
  hr
private theorem pcp039_ev4_s1_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      5715 128 pcp039_ev4_s1_boxes_c4 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp039_ev4_s1_242 <|
  checkEvenSegFast_nil (by decide)
theorem pcp039_ev4_s1_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp039_m11 pcp039_m12 pcp039_m22
      pcp039_m11Col pcp039_m12Col pcp039_m22Col
      pcp039_hsI pcp039_hσI pcp039_heI
      4 48 1 6144 128
      1353 256 pcp039_ev4_s1_boxes = true :=
  pcp039_ev4_s1_ok_s0 <|
  pcp039_ev4_s1_ok_s1 <|
  pcp039_ev4_s1_ok_s2 <|
  pcp039_ev4_s1_ok_s3 <|
  pcp039_ev4_s1_ok_last

theorem pcp039_ev4_s1 :
    OnRect 1021 1024 2480 2500 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 4
        1353 256 6144 128) :=
  pcp039_evenSeg 4 1353 256 (by decide) 6144 128 (by decide)
    pcp039_ev4_s1_boxes rfl pcp039_ev4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
