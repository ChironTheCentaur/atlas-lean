/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP128Core

/-!
# Parent Odd Continuum Chunk 4 for `[509/1000,1021/2000]x[101/80,253/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp128_od4_s0_0 :
    pcp128_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_1 :
    pcp128_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_2 :
    pcp128_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_3 :
    pcp128_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_4 :
    pcp128_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_5 :
    pcp128_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_6 :
    pcp128_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_7 :
    pcp128_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_8 :
    pcp128_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_9 :
    pcp128_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_10 :
    pcp128_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_11 :
    pcp128_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_12 :
    pcp128_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_13 :
    pcp128_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_14 :
    pcp128_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_15 :
    pcp128_odBoxOk 4
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_16 :
    pcp128_odBoxOk 4
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_17 :
    pcp128_odBoxOk 4
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_18 :
    pcp128_odBoxOk 4
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_19 :
    pcp128_odBoxOk 4
      ⟨197, 198, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_20 :
    pcp128_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_21 :
    pcp128_odBoxOk 4
      ⟨199, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_22 :
    pcp128_odBoxOk 4
      ⟨201, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_23 :
    pcp128_odBoxOk 4
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_24 :
    pcp128_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_25 :
    pcp128_odBoxOk 4
      ⟨207, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_26 :
    pcp128_odBoxOk 4
      ⟨209, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_27 :
    pcp128_odBoxOk 4
      ⟨211, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_28 :
    pcp128_odBoxOk 4
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_29 :
    pcp128_odBoxOk 4
      ⟨219, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_30 :
    pcp128_odBoxOk 4
      ⟨223, 227, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_31 :
    pcp128_odBoxOk 4
      ⟨227, 231, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_32 :
    pcp128_odBoxOk 4
      ⟨231, 235, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_33 :
    pcp128_odBoxOk 4
      ⟨235, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_34 :
    pcp128_odBoxOk 4
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_35 :
    pcp128_odBoxOk 4
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_36 :
    pcp128_odBoxOk 4
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_37 :
    pcp128_odBoxOk 4
      ⟨251, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_38 :
    pcp128_odBoxOk 4
      ⟨255, 263, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_39 :
    pcp128_odBoxOk 4
      ⟨263, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_40 :
    pcp128_odBoxOk 4
      ⟨271, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_41 :
    pcp128_odBoxOk 4
      ⟨279, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_42 :
    pcp128_odBoxOk 4
      ⟨287, 295, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_43 :
    pcp128_odBoxOk 4
      ⟨295, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_44 :
    pcp128_odBoxOk 4
      ⟨303, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_45 :
    pcp128_odBoxOk 4
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_46 :
    pcp128_odBoxOk 4
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_47 :
    pcp128_odBoxOk 4
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_48 :
    pcp128_odBoxOk 4
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_49 :
    pcp128_odBoxOk 4
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_50 :
    pcp128_odBoxOk 4
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_51 :
    pcp128_odBoxOk 4
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_52 :
    pcp128_odBoxOk 4
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_53 :
    pcp128_odBoxOk 4
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_54 :
    pcp128_odBoxOk 4
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_55 :
    pcp128_odBoxOk 4
      ⟨391, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_56 :
    pcp128_odBoxOk 4
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_57 :
    pcp128_odBoxOk 4
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_58 :
    pcp128_odBoxOk 4
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_59 :
    pcp128_odBoxOk 4
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_60 :
    pcp128_odBoxOk 4
      ⟨431, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_61 :
    pcp128_odBoxOk 4
      ⟨447, 463, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_62 :
    pcp128_odBoxOk 4
      ⟨463, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_63 :
    pcp128_odBoxOk 4
      ⟨479, 495, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_64 :
    pcp128_odBoxOk 4
      ⟨495, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_65 :
    pcp128_odBoxOk 4
      ⟨511, 527, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_66 :
    pcp128_odBoxOk 4
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_67 :
    pcp128_odBoxOk 4
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_68 :
    pcp128_odBoxOk 4
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_69 :
    pcp128_odBoxOk 4
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_70 :
    pcp128_odBoxOk 4
      ⟨591, 623, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_71 :
    pcp128_odBoxOk 4
      ⟨623, 655, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_72 :
    pcp128_odBoxOk 4
      ⟨655, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_73 :
    pcp128_odBoxOk 4
      ⟨687, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_74 :
    pcp128_odBoxOk 4
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_75 :
    pcp128_odBoxOk 4
      ⟨751, 783, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_76 :
    pcp128_odBoxOk 4
      ⟨783, 815, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_77 :
    pcp128_odBoxOk 4
      ⟨815, 847, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_78 :
    pcp128_odBoxOk 4
      ⟨847, 879, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_79 :
    pcp128_odBoxOk 4
      ⟨879, 943, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_80 :
    pcp128_odBoxOk 4
      ⟨943, 1007, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_81 :
    pcp128_odBoxOk 4
      ⟨1007, 1071, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_82 :
    pcp128_odBoxOk 4
      ⟨1071, 1135, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_83 :
    pcp128_odBoxOk 4
      ⟨1135, 1199, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_84 :
    pcp128_odBoxOk 4
      ⟨1199, 1263, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_85 :
    pcp128_odBoxOk 4
      ⟨1263, 1327, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_86 :
    pcp128_odBoxOk 4
      ⟨1327, 1391, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_87 :
    pcp128_odBoxOk 4
      ⟨1391, 1455, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp128_od4_s0_88 :
    pcp128_odBoxOk 4
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp128_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 1, true⟩, ⟨41, 42, 8, 43, 9, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 9, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 10, 1, false⟩,
   ⟨93, 94, 16, 43, 12, 1, false⟩, ⟨188, 189, 32, 43, 10, 1, false⟩,
   ⟨189, 190, 32, 43, 10, 1, false⟩, ⟨190, 191, 32, 43, 11, 1, false⟩,
   ⟨191, 192, 32, 43, 11, 1, false⟩, ⟨192, 193, 32, 42, 11, 1, false⟩,
   ⟨193, 194, 32, 42, 12, 1, false⟩, ⟨194, 195, 32, 42, 11, 1, false⟩,
   ⟨195, 196, 32, 42, 11, 1, false⟩, ⟨196, 197, 32, 42, 10, 1, false⟩,
   ⟨197, 198, 32, 42, 10, 1, false⟩, ⟨198, 199, 32, 42, 10, 1, false⟩,
   ⟨199, 201, 32, 42, 11, 1, false⟩, ⟨201, 203, 32, 42, 10, 1, false⟩,
   ⟨203, 205, 32, 42, 9, 1, false⟩, ⟨205, 207, 32, 42, 9, 1, false⟩,
   ⟨207, 209, 32, 42, 8, 1, false⟩, ⟨209, 211, 32, 42, 8, 1, false⟩,
   ⟨211, 215, 32, 42, 10, 1, false⟩, ⟨215, 219, 32, 42, 9, 1, false⟩,
   ⟨219, 223, 32, 42, 8, 1, false⟩, ⟨223, 227, 32, 42, 8, 1, false⟩,
   ⟨227, 231, 32, 41, 7, 1, false⟩, ⟨231, 235, 32, 41, 7, 1, false⟩,
   ⟨235, 239, 32, 41, 7, 1, false⟩, ⟨239, 243, 32, 41, 7, 1, false⟩,
   ⟨243, 247, 32, 41, 7, 1, false⟩, ⟨247, 251, 32, 41, 7, 1, false⟩,
   ⟨251, 255, 32, 41, 7, 1, false⟩, ⟨255, 263, 32, 41, 10, 1, false⟩,
   ⟨263, 271, 32, 40, 8, 1, false⟩, ⟨271, 279, 32, 40, 8, 1, false⟩,
   ⟨279, 287, 32, 40, 7, 1, false⟩, ⟨287, 295, 32, 40, 7, 1, false⟩,
   ⟨295, 303, 32, 39, 7, 1, false⟩, ⟨303, 311, 32, 39, 7, 1, false⟩,
   ⟨311, 319, 32, 39, 7, 1, false⟩, ⟨319, 327, 32, 39, 7, 1, false⟩,
   ⟨327, 335, 32, 38, 7, 1, false⟩, ⟨335, 343, 32, 38, 7, 1, false⟩,
   ⟨343, 351, 32, 38, 6, 1, false⟩, ⟨351, 359, 32, 38, 6, 1, false⟩,
   ⟨359, 367, 32, 37, 6, 1, false⟩, ⟨367, 375, 32, 37, 6, 1, false⟩,
   ⟨375, 383, 32, 37, 6, 1, false⟩, ⟨383, 391, 32, 37, 6, 1, false⟩,
   ⟨391, 399, 32, 36, 5, 1, false⟩, ⟨399, 407, 32, 36, 5, 1, false⟩,
   ⟨407, 415, 32, 36, 5, 1, false⟩, ⟨415, 423, 32, 36, 5, 1, false⟩,
   ⟨423, 431, 32, 35, 5, 1, false⟩]
def pcp128_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨431, 447, 32, 35, 7, 1, false⟩, ⟨447, 463, 32, 35, 6, 1, false⟩,
   ⟨463, 479, 32, 34, 6, 1, false⟩, ⟨479, 495, 32, 34, 5, 1, false⟩,
   ⟨495, 511, 32, 33, 5, 1, false⟩, ⟨511, 527, 32, 33, 7, 0, false⟩,
   ⟨527, 543, 32, 32, 6, 0, false⟩, ⟨543, 559, 32, 32, 5, 0, false⟩,
   ⟨559, 575, 32, 31, 5, 0, false⟩, ⟨575, 591, 32, 31, 5, 0, false⟩,
   ⟨591, 623, 32, 30, 6, 1, false⟩, ⟨623, 655, 32, 29, 6, 0, false⟩,
   ⟨655, 687, 32, 28, 5, 0, false⟩, ⟨687, 719, 32, 27, 5, 0, false⟩,
   ⟨719, 751, 32, 26, 5, 0, false⟩, ⟨751, 783, 32, 25, 4, 0, false⟩,
   ⟨783, 815, 32, 24, 4, 0, false⟩, ⟨815, 847, 32, 23, 4, 0, false⟩,
   ⟨847, 879, 32, 22, 4, 0, false⟩, ⟨879, 943, 32, 21, 6, 0, false⟩,
   ⟨943, 1007, 32, 19, 5, 0, false⟩, ⟨1007, 1071, 32, 17, 5, 0, false⟩,
   ⟨1071, 1135, 32, 15, 5, 0, false⟩, ⟨1135, 1199, 32, 13, 4, 0, false⟩,
   ⟨1199, 1263, 32, 11, 4, 0, false⟩, ⟨1263, 1327, 32, 9, 4, 0, false⟩,
   ⟨1327, 1391, 32, 7, 4, 0, false⟩, ⟨1391, 1455, 32, 5, 4, 0, false⟩,
   ⟨1455, 1536, 32, 3, 3, 0, false⟩]
def pcp128_od4_s0_boxes : List OddFastBox :=
  pcp128_od4_s0_boxes_c0 ++ pcp128_od4_s0_boxes_c1
private theorem pcp128_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 4 48 1 1536 32
      431 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 4 48 1 1536 32
      40 8 (pcp128_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_59 <|
  hr
private theorem pcp128_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 4 48 1 1536 32
      431 32 pcp128_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp128_od4_s0_88 <|
  checkOddSegFast_nil (by decide)
theorem pcp128_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp128_pPos pcp128_pNeg pcp128_pPosCol pcp128_pNegCol
      1018 1021 2525 2530 2000 4 48 1 1536 32
      40 8 pcp128_od4_s0_boxes = true :=
  pcp128_od4_s0_ok_s0 <|
  pcp128_od4_s0_ok_last

theorem pcp128_od4_s0 :
    OnRect 1018 1021 2525 2530 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 4
        40 8 1536 32) :=
  pcp128_oddSeg 4 40 8 (by decide) 1536 32 (by decide)
    pcp128_od4_s0_boxes rfl pcp128_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
