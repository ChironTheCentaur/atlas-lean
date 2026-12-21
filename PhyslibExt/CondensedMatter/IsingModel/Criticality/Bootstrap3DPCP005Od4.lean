/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP005Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp005_od4_s0_0 :
    pcp005_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_1 :
    pcp005_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_2 :
    pcp005_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_3 :
    pcp005_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_4 :
    pcp005_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_5 :
    pcp005_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_6 :
    pcp005_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_7 :
    pcp005_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_8 :
    pcp005_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_9 :
    pcp005_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_10 :
    pcp005_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_11 :
    pcp005_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_12 :
    pcp005_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_13 :
    pcp005_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_14 :
    pcp005_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_15 :
    pcp005_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_16 :
    pcp005_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_17 :
    pcp005_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_18 :
    pcp005_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_19 :
    pcp005_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_20 :
    pcp005_odBoxOk 4
      ⟨96, 97, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_21 :
    pcp005_odBoxOk 4
      ⟨97, 98, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_22 :
    pcp005_odBoxOk 4
      ⟨98, 99, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_23 :
    pcp005_odBoxOk 4
      ⟨99, 100, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_24 :
    pcp005_odBoxOk 4
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_25 :
    pcp005_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_26 :
    pcp005_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_27 :
    pcp005_odBoxOk 4
      ⟨103, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_28 :
    pcp005_odBoxOk 4
      ⟨105, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_29 :
    pcp005_odBoxOk 4
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_30 :
    pcp005_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_31 :
    pcp005_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_32 :
    pcp005_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_33 :
    pcp005_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_34 :
    pcp005_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_35 :
    pcp005_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_36 :
    pcp005_odBoxOk 4
      ⟨121, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_37 :
    pcp005_odBoxOk 4
      ⟨125, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_38 :
    pcp005_odBoxOk 4
      ⟨129, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_39 :
    pcp005_odBoxOk 4
      ⟨133, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_40 :
    pcp005_odBoxOk 4
      ⟨137, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_41 :
    pcp005_odBoxOk 4
      ⟨141, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_42 :
    pcp005_odBoxOk 4
      ⟨145, 149, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_43 :
    pcp005_odBoxOk 4
      ⟨149, 153, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_44 :
    pcp005_odBoxOk 4
      ⟨153, 157, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_45 :
    pcp005_odBoxOk 4
      ⟨157, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_46 :
    pcp005_odBoxOk 4
      ⟨161, 165, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_47 :
    pcp005_odBoxOk 4
      ⟨165, 169, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_48 :
    pcp005_odBoxOk 4
      ⟨169, 173, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_49 :
    pcp005_odBoxOk 4
      ⟨173, 177, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_50 :
    pcp005_odBoxOk 4
      ⟨177, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_51 :
    pcp005_odBoxOk 4
      ⟨185, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_52 :
    pcp005_odBoxOk 4
      ⟨193, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_53 :
    pcp005_odBoxOk 4
      ⟨201, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_54 :
    pcp005_odBoxOk 4
      ⟨209, 217, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_55 :
    pcp005_odBoxOk 4
      ⟨217, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_56 :
    pcp005_odBoxOk 4
      ⟨225, 233, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_57 :
    pcp005_odBoxOk 4
      ⟨233, 241, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_58 :
    pcp005_odBoxOk 4
      ⟨241, 249, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_59 :
    pcp005_odBoxOk 4
      ⟨249, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_60 :
    pcp005_odBoxOk 4
      ⟨257, 265, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_61 :
    pcp005_odBoxOk 4
      ⟨265, 273, 16, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_62 :
    pcp005_odBoxOk 4
      ⟨273, 289, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_63 :
    pcp005_odBoxOk 4
      ⟨289, 305, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_64 :
    pcp005_odBoxOk 4
      ⟨305, 321, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_65 :
    pcp005_odBoxOk 4
      ⟨321, 337, 16, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_66 :
    pcp005_odBoxOk 4
      ⟨337, 353, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_67 :
    pcp005_odBoxOk 4
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_68 :
    pcp005_odBoxOk 4
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_69 :
    pcp005_odBoxOk 4
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_70 :
    pcp005_odBoxOk 4
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_71 :
    pcp005_odBoxOk 4
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_72 :
    pcp005_odBoxOk 4
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_73 :
    pcp005_odBoxOk 4
      ⟨449, 481, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_74 :
    pcp005_odBoxOk 4
      ⟨481, 513, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_75 :
    pcp005_odBoxOk 4
      ⟨513, 545, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_76 :
    pcp005_odBoxOk 4
      ⟨545, 577, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_77 :
    pcp005_odBoxOk 4
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_78 :
    pcp005_odBoxOk 4
      ⟨609, 641, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_79 :
    pcp005_odBoxOk 4
      ⟨641, 673, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_80 :
    pcp005_odBoxOk 4
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_81 :
    pcp005_odBoxOk 4
      ⟨1410, 1473, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od4_s0_82 :
    pcp005_odBoxOk 4
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp005_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨80, 81, 16, 43, 13, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 11, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 13, 1, false⟩,
   ⟨184, 185, 32, 43, 10, 1, false⟩, ⟨185, 186, 32, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 11, 1, false⟩,
   ⟨96, 97, 16, 42, 13, 1, false⟩, ⟨97, 98, 16, 42, 11, 1, false⟩, ⟨98, 99, 16, 42, 10, 1, false⟩,
   ⟨99, 100, 16, 42, 10, 1, false⟩, ⟨100, 101, 16, 42, 9, 1, false⟩,
   ⟨101, 102, 16, 42, 9, 1, false⟩, ⟨102, 103, 16, 42, 9, 1, false⟩,
   ⟨103, 105, 16, 42, 11, 1, false⟩, ⟨105, 107, 16, 42, 9, 1, false⟩,
   ⟨107, 109, 16, 42, 9, 1, false⟩, ⟨109, 111, 16, 42, 8, 1, false⟩,
   ⟨111, 113, 16, 42, 8, 1, false⟩, ⟨113, 115, 16, 41, 7, 1, false⟩,
   ⟨115, 117, 16, 41, 7, 1, false⟩, ⟨117, 119, 16, 41, 7, 1, false⟩,
   ⟨119, 121, 16, 41, 7, 1, false⟩, ⟨121, 125, 16, 41, 9, 1, false⟩,
   ⟨125, 129, 16, 41, 8, 1, false⟩, ⟨129, 133, 16, 40, 7, 1, false⟩,
   ⟨133, 137, 16, 40, 7, 1, false⟩, ⟨137, 141, 16, 40, 7, 1, false⟩,
   ⟨141, 145, 16, 40, 7, 1, false⟩, ⟨145, 149, 16, 39, 6, 1, false⟩,
   ⟨149, 153, 16, 39, 6, 1, false⟩, ⟨153, 157, 16, 39, 6, 1, false⟩,
   ⟨157, 161, 16, 39, 6, 1, false⟩, ⟨161, 165, 16, 38, 5, 1, false⟩,
   ⟨165, 169, 16, 38, 5, 1, false⟩, ⟨169, 173, 16, 38, 5, 1, false⟩,
   ⟨173, 177, 16, 38, 5, 1, false⟩, ⟨177, 185, 16, 37, 8, 1, false⟩,
   ⟨185, 193, 16, 37, 7, 1, false⟩, ⟨193, 201, 16, 36, 6, 1, false⟩,
   ⟨201, 209, 16, 36, 6, 1, false⟩, ⟨209, 217, 16, 35, 5, 1, false⟩,
   ⟨217, 225, 16, 35, 5, 1, false⟩, ⟨225, 233, 16, 34, 5, 1, false⟩,
   ⟨233, 241, 16, 34, 5, 1, false⟩, ⟨241, 249, 16, 33, 5, 1, false⟩,
   ⟨249, 257, 16, 33, 5, 1, false⟩]
def pcp005_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨257, 265, 16, 32, 5, 1, false⟩, ⟨265, 273, 16, 32, 4, 1, false⟩,
   ⟨273, 289, 16, 31, 7, 1, false⟩, ⟨289, 305, 16, 30, 6, 1, false⟩,
   ⟨305, 321, 16, 29, 5, 1, false⟩, ⟨321, 337, 16, 28, 8, 0, false⟩,
   ⟨337, 353, 16, 27, 6, 0, false⟩, ⟨353, 369, 16, 26, 5, 0, false⟩,
   ⟨369, 385, 16, 25, 5, 0, false⟩, ⟨385, 401, 16, 24, 5, 0, false⟩,
   ⟨401, 417, 16, 23, 4, 0, false⟩, ⟨417, 433, 16, 22, 4, 0, false⟩,
   ⟨433, 449, 16, 21, 4, 0, false⟩, ⟨449, 481, 16, 20, 6, 1, false⟩,
   ⟨481, 513, 16, 18, 6, 0, false⟩, ⟨513, 545, 16, 16, 5, 0, false⟩,
   ⟨545, 577, 16, 14, 5, 0, false⟩, ⟨577, 609, 16, 12, 5, 0, false⟩,
   ⟨609, 641, 16, 10, 4, 0, false⟩, ⟨641, 673, 16, 8, 4, 0, false⟩,
   ⟨673, 705, 16, 6, 4, 0, false⟩, ⟨1410, 1473, 32, 4, 3, 0, false⟩,
   ⟨1473, 1536, 32, 2, 2, 0, false⟩]
def pcp005_od4_s0_boxes : List OddFastBox :=
  pcp005_od4_s0_boxes_c0 ++ pcp005_od4_s0_boxes_c1
private theorem pcp005_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 4 48 1 1536 32
      257 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 4 48 1 1536 32
      80 16 (pcp005_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_59 <|
  hr
private theorem pcp005_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 4 48 1 1536 32
      257 16 pcp005_od4_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od4_s0_82 <|
  checkOddSegFast_nil (by decide)
theorem pcp005_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 4 48 1 1536 32
      80 16 pcp005_od4_s0_boxes = true :=
  pcp005_od4_s0_ok_s0 <|
  pcp005_od4_s0_ok_last

theorem pcp005_od4_s0 :
    OnRect 1027 1030 2460 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp005_alpha 48 1 4
        80 16 1536 32) :=
  pcp005_oddSeg 4 80 16 (by decide) 1536 32 (by decide)
    pcp005_od4_s0_boxes rfl pcp005_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
