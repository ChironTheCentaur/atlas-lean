/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP080Core

/-!
# Parent Odd Continuum Chunk 8 for `[509/1000,1021/2000]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp080_od8_s0_0 :
    pcp080_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_1 :
    pcp080_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_2 :
    pcp080_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_3 :
    pcp080_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_4 :
    pcp080_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_5 :
    pcp080_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_6 :
    pcp080_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_7 :
    pcp080_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_8 :
    pcp080_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_9 :
    pcp080_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_10 :
    pcp080_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_11 :
    pcp080_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_12 :
    pcp080_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_13 :
    pcp080_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_14 :
    pcp080_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_15 :
    pcp080_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_16 :
    pcp080_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_17 :
    pcp080_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_18 :
    pcp080_odBoxOk 8
      ⟨325, 326, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_19 :
    pcp080_odBoxOk 8
      ⟨326, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_20 :
    pcp080_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_21 :
    pcp080_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_22 :
    pcp080_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_23 :
    pcp080_odBoxOk 8
      ⟨165, 166, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_24 :
    pcp080_odBoxOk 8
      ⟨166, 167, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_25 :
    pcp080_odBoxOk 8
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_26 :
    pcp080_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_27 :
    pcp080_odBoxOk 8
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_28 :
    pcp080_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_29 :
    pcp080_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_30 :
    pcp080_odBoxOk 8
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_31 :
    pcp080_odBoxOk 8
      ⟨173, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_32 :
    pcp080_odBoxOk 8
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_33 :
    pcp080_odBoxOk 8
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_34 :
    pcp080_odBoxOk 8
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_35 :
    pcp080_odBoxOk 8
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_36 :
    pcp080_odBoxOk 8
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_37 :
    pcp080_odBoxOk 8
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_38 :
    pcp080_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_39 :
    pcp080_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_40 :
    pcp080_odBoxOk 8
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_41 :
    pcp080_odBoxOk 8
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_42 :
    pcp080_odBoxOk 8
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_43 :
    pcp080_odBoxOk 8
      ⟨197, 201, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_44 :
    pcp080_odBoxOk 8
      ⟨201, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_45 :
    pcp080_odBoxOk 8
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_46 :
    pcp080_odBoxOk 8
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_47 :
    pcp080_odBoxOk 8
      ⟨213, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_48 :
    pcp080_odBoxOk 8
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_49 :
    pcp080_odBoxOk 8
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_50 :
    pcp080_odBoxOk 8
      ⟨225, 229, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_51 :
    pcp080_odBoxOk 8
      ⟨229, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_52 :
    pcp080_odBoxOk 8
      ⟨233, 237, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_53 :
    pcp080_odBoxOk 8
      ⟨237, 241, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_54 :
    pcp080_odBoxOk 8
      ⟨241, 245, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_55 :
    pcp080_odBoxOk 8
      ⟨245, 253, 16, 33, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_56 :
    pcp080_odBoxOk 8
      ⟨253, 261, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_57 :
    pcp080_odBoxOk 8
      ⟨261, 269, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_58 :
    pcp080_odBoxOk 8
      ⟨269, 277, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_59 :
    pcp080_odBoxOk 8
      ⟨277, 285, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_60 :
    pcp080_odBoxOk 8
      ⟨285, 293, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_61 :
    pcp080_odBoxOk 8
      ⟨293, 301, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_62 :
    pcp080_odBoxOk 8
      ⟨301, 309, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_63 :
    pcp080_odBoxOk 8
      ⟨309, 317, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_64 :
    pcp080_odBoxOk 8
      ⟨317, 325, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_65 :
    pcp080_odBoxOk 8
      ⟨325, 341, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_66 :
    pcp080_odBoxOk 8
      ⟨341, 357, 16, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_67 :
    pcp080_odBoxOk 8
      ⟨357, 373, 16, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_68 :
    pcp080_odBoxOk 8
      ⟨373, 389, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_69 :
    pcp080_odBoxOk 8
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_70 :
    pcp080_odBoxOk 8
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_71 :
    pcp080_odBoxOk 8
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_72 :
    pcp080_odBoxOk 8
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_73 :
    pcp080_odBoxOk 8
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_74 :
    pcp080_odBoxOk 8
      ⟨469, 501, 16, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_75 :
    pcp080_odBoxOk 8
      ⟨501, 533, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_76 :
    pcp080_odBoxOk 8
      ⟨533, 565, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_77 :
    pcp080_odBoxOk 8
      ⟨565, 597, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_78 :
    pcp080_odBoxOk 8
      ⟨597, 629, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_79 :
    pcp080_odBoxOk 8
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_80 :
    pcp080_odBoxOk 8
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_81 :
    pcp080_odBoxOk 8
      ⟨693, 725, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od8_s0_82 :
    pcp080_odBoxOk 8
      ⟨725, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp080_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨158, 159, 16, 39, 11, 1, false⟩, ⟨318, 319, 32, 39, 9, 1, false⟩,
   ⟨319, 320, 32, 39, 10, 1, false⟩, ⟨320, 321, 32, 38, 10, 1, false⟩,
   ⟨321, 322, 32, 38, 10, 1, false⟩, ⟨322, 323, 32, 38, 10, 1, false⟩,
   ⟨323, 324, 32, 38, 11, 1, false⟩, ⟨324, 325, 32, 38, 11, 1, false⟩,
   ⟨325, 326, 32, 38, 10, 1, false⟩, ⟨326, 327, 32, 38, 10, 1, false⟩,
   ⟨327, 328, 32, 38, 10, 1, false⟩, ⟨328, 329, 32, 38, 10, 1, false⟩,
   ⟨329, 330, 32, 38, 9, 1, false⟩, ⟨165, 166, 16, 38, 12, 1, false⟩,
   ⟨166, 167, 16, 38, 10, 1, false⟩, ⟨167, 168, 16, 38, 9, 1, false⟩,
   ⟨168, 169, 16, 38, 9, 1, false⟩, ⟨169, 170, 16, 38, 8, 1, false⟩,
   ⟨170, 171, 16, 38, 8, 1, false⟩, ⟨171, 172, 16, 38, 8, 1, false⟩,
   ⟨172, 173, 16, 38, 7, 1, false⟩, ⟨173, 175, 16, 38, 9, 1, false⟩,
   ⟨175, 177, 16, 38, 8, 1, false⟩, ⟨177, 179, 16, 37, 8, 1, false⟩,
   ⟨179, 181, 16, 37, 7, 1, false⟩, ⟨181, 183, 16, 37, 7, 1, false⟩,
   ⟨183, 185, 16, 37, 7, 1, false⟩, ⟨185, 187, 16, 37, 7, 1, false⟩,
   ⟨187, 189, 16, 37, 7, 1, false⟩, ⟨189, 191, 16, 37, 7, 1, false⟩,
   ⟨191, 193, 16, 37, 6, 1, false⟩, ⟨193, 195, 16, 36, 6, 1, false⟩,
   ⟨195, 197, 16, 36, 6, 1, false⟩, ⟨197, 201, 16, 36, 9, 1, false⟩,
   ⟨201, 205, 16, 36, 7, 1, false⟩, ⟨205, 209, 16, 36, 7, 1, false⟩,
   ⟨209, 213, 16, 35, 7, 1, false⟩, ⟨213, 217, 16, 35, 7, 1, false⟩,
   ⟨217, 221, 16, 35, 6, 1, false⟩, ⟨221, 225, 16, 35, 6, 1, false⟩,
   ⟨225, 229, 16, 34, 6, 1, false⟩, ⟨229, 233, 16, 34, 6, 1, false⟩,
   ⟨233, 237, 16, 34, 5, 1, false⟩, ⟨237, 241, 16, 34, 5, 1, false⟩,
   ⟨241, 245, 16, 33, 5, 1, false⟩, ⟨245, 253, 16, 33, 9, 1, false⟩,
   ⟨253, 261, 16, 33, 7, 1, false⟩, ⟨261, 269, 16, 32, 6, 1, false⟩,
   ⟨269, 277, 16, 32, 6, 1, false⟩, ⟨277, 285, 16, 31, 5, 1, false⟩]
def pcp080_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨285, 293, 16, 31, 5, 1, false⟩, ⟨293, 301, 16, 30, 5, 1, false⟩,
   ⟨301, 309, 16, 30, 5, 1, false⟩, ⟨309, 317, 16, 29, 5, 1, false⟩,
   ⟨317, 325, 16, 29, 5, 1, false⟩, ⟨325, 341, 16, 28, 6, 1, false⟩,
   ⟨341, 357, 16, 27, 6, 1, false⟩, ⟨357, 373, 16, 26, 5, 1, false⟩,
   ⟨373, 389, 16, 25, 6, 0, false⟩, ⟨389, 405, 16, 24, 5, 0, false⟩,
   ⟨405, 421, 16, 23, 5, 0, false⟩, ⟨421, 437, 16, 22, 5, 0, false⟩,
   ⟨437, 453, 16, 21, 4, 0, false⟩, ⟨453, 469, 16, 20, 4, 0, false⟩,
   ⟨469, 501, 16, 19, 6, 1, false⟩, ⟨501, 533, 16, 17, 6, 0, false⟩,
   ⟨533, 565, 16, 15, 5, 0, false⟩, ⟨565, 597, 16, 13, 5, 0, false⟩,
   ⟨597, 629, 16, 11, 5, 0, false⟩, ⟨629, 661, 16, 9, 4, 0, false⟩,
   ⟨661, 693, 16, 7, 4, 0, false⟩, ⟨693, 725, 16, 5, 4, 0, false⟩, ⟨725, 768, 16, 3, 3, 0, false⟩]
def pcp080_od8_s0_boxes : List OddFastBox :=
  pcp080_od8_s0_boxes_c0 ++ pcp080_od8_s0_boxes_c1
private theorem pcp080_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 8 48 1 768 16
      285 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 8 48 1 768 16
      72 8 (pcp080_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_59 <|
  hr
private theorem pcp080_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 8 48 1 768 16
      285 16 pcp080_od8_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od8_s0_82 <|
  checkOddSegFast_nil (by decide)
theorem pcp080_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 8 48 1 768 16
      72 8 pcp080_od8_s0_boxes = true :=
  pcp080_od8_s0_ok_s0 <|
  pcp080_od8_s0_ok_last

theorem pcp080_od8_s0 :
    OnRect 1018 1021 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp080_alpha 48 1 8
        72 8 768 16) :=
  pcp080_oddSeg 8 72 8 (by decide) 768 16 (by decide)
    pcp080_od8_s0_boxes rfl pcp080_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
