/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS33Core

/-!
# Single Spin Chunk 2 for `[0.5089, 0.5090] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS33` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS33_sp6_0 :
    ltS33_boxOk 6 ⟨896, 897, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_1 :
    ltS33_boxOk 6 ⟨897, 898, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_2 :
    ltS33_boxOk 6 ⟨1796, 1797, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_3 :
    ltS33_boxOk 6 ⟨1797, 1798, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_4 :
    ltS33_boxOk 6 ⟨1798, 1799, 256, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_5 :
    ltS33_boxOk 6 ⟨7196, 7197, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_6 :
    ltS33_boxOk 6 ⟨7197, 7198, 1024, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_7 :
    ltS33_boxOk 6 ⟨14396, 14397, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_8 :
    ltS33_boxOk 6 ⟨14397, 14398, 2048, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_9 :
    ltS33_boxOk 6 ⟨14398, 14399, 2048, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_10 :
    ltS33_boxOk 6 ⟨14399, 14401, 2048, 33, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_11 :
    ltS33_boxOk 6 ⟨14401, 14405, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_12 :
    ltS33_boxOk 6 ⟨14405, 14413, 2048, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_13 :
    ltS33_boxOk 6 ⟨14413, 14421, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_14 :
    ltS33_boxOk 6 ⟨14421, 14437, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_15 :
    ltS33_boxOk 6 ⟨14437, 14453, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_16 :
    ltS33_boxOk 6 ⟨14453, 14485, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_17 :
    ltS33_boxOk 6 ⟨14485, 14517, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_18 :
    ltS33_boxOk 6 ⟨14517, 14549, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_19 :
    ltS33_boxOk 6 ⟨14549, 14613, 2048, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_20 :
    ltS33_boxOk 6 ⟨14613, 14677, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_21 :
    ltS33_boxOk 6 ⟨14677, 14741, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_22 :
    ltS33_boxOk 6 ⟨14741, 14805, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_23 :
    ltS33_boxOk 6 ⟨14805, 14869, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_24 :
    ltS33_boxOk 6 ⟨14869, 14997, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_25 :
    ltS33_boxOk 6 ⟨14997, 15125, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_26 :
    ltS33_boxOk 6 ⟨15125, 15253, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_27 :
    ltS33_boxOk 6 ⟨15253, 15381, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_28 :
    ltS33_boxOk 6 ⟨15381, 15509, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_29 :
    ltS33_boxOk 6 ⟨15509, 15637, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_30 :
    ltS33_boxOk 6 ⟨15637, 15765, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_31 :
    ltS33_boxOk 6 ⟨15765, 15893, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_32 :
    ltS33_boxOk 6 ⟨15893, 16021, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_33 :
    ltS33_boxOk 6 ⟨16021, 16277, 2048, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_34 :
    ltS33_boxOk 6 ⟨16277, 16533, 2048, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_35 :
    ltS33_boxOk 6 ⟨16533, 16789, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_36 :
    ltS33_boxOk 6 ⟨16789, 17045, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_37 :
    ltS33_boxOk 6 ⟨17045, 17301, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_38 :
    ltS33_boxOk 6 ⟨17301, 17557, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_39 :
    ltS33_boxOk 6 ⟨17557, 17813, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_40 :
    ltS33_boxOk 6 ⟨17813, 18069, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_41 :
    ltS33_boxOk 6 ⟨18069, 18325, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_42 :
    ltS33_boxOk 6 ⟨18325, 18581, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_43 :
    ltS33_boxOk 6 ⟨18581, 18837, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_44 :
    ltS33_boxOk 6 ⟨18837, 19093, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_45 :
    ltS33_boxOk 6 ⟨19093, 19349, 2048, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_46 :
    ltS33_boxOk 6 ⟨19349, 19605, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_47 :
    ltS33_boxOk 6 ⟨19605, 19861, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_48 :
    ltS33_boxOk 6 ⟨19861, 20117, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_49 :
    ltS33_boxOk 6 ⟨20117, 20373, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_50 :
    ltS33_boxOk 6 ⟨20373, 20629, 2048, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_51 :
    ltS33_boxOk 6 ⟨20629, 20885, 2048, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_52 :
    ltS33_boxOk 6 ⟨20885, 21141, 2048, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_53 :
    ltS33_boxOk 6 ⟨21141, 21397, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_54 :
    ltS33_boxOk 6 ⟨21397, 21653, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_55 :
    ltS33_boxOk 6 ⟨21653, 21909, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_56 :
    ltS33_boxOk 6 ⟨21909, 22421, 2048, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_57 :
    ltS33_boxOk 6 ⟨22421, 22933, 2048, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_58 :
    ltS33_boxOk 6 ⟨22933, 23445, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_59 :
    ltS33_boxOk 6 ⟨23445, 23957, 2048, 31, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_60 :
    ltS33_boxOk 6 ⟨23957, 24469, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_61 :
    ltS33_boxOk 6 ⟨24469, 24981, 2048, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_62 :
    ltS33_boxOk 6 ⟨24981, 25493, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_63 :
    ltS33_boxOk 6 ⟨25493, 26005, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_64 :
    ltS33_boxOk 6 ⟨26005, 26517, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_65 :
    ltS33_boxOk 6 ⟨26517, 27029, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_66 :
    ltS33_boxOk 6 ⟨27029, 27541, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_67 :
    ltS33_boxOk 6 ⟨27541, 28565, 2048, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_68 :
    ltS33_boxOk 6 ⟨28565, 29589, 2048, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_69 :
    ltS33_boxOk 6 ⟨29589, 30613, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_70 :
    ltS33_boxOk 6 ⟨30613, 31637, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_71 :
    ltS33_boxOk 6 ⟨31637, 32661, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_72 :
    ltS33_boxOk 6 ⟨32661, 33685, 2048, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_73 :
    ltS33_boxOk 6 ⟨33685, 34709, 2048, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_74 :
    ltS33_boxOk 6 ⟨34709, 35733, 2048, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_75 :
    ltS33_boxOk 6 ⟨35733, 36757, 2048, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_76 :
    ltS33_boxOk 6 ⟨36757, 37781, 2048, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_77 :
    ltS33_boxOk 6 ⟨37781, 38805, 2048, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_78 :
    ltS33_boxOk 6 ⟨38805, 40853, 2048, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_79 :
    ltS33_boxOk 6 ⟨40853, 42901, 2048, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_80 :
    ltS33_boxOk 6 ⟨42901, 44949, 2048, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_81 :
    ltS33_boxOk 6 ⟨44949, 46997, 2048, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_82 :
    ltS33_boxOk 6 ⟨46997, 49045, 2048, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_83 :
    ltS33_boxOk 6 ⟨49045, 51093, 2048, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_84 :
    ltS33_boxOk 6 ⟨51093, 53141, 2048, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_85 :
    ltS33_boxOk 6 ⟨53141, 55189, 2048, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_86 :
    ltS33_boxOk 6 ⟨55189, 57237, 2048, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_87 :
    ltS33_boxOk 6 ⟨57237, 59285, 2048, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_88 :
    ltS33_boxOk 6 ⟨59285, 61333, 2048, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_89 :
    ltS33_boxOk 6 ⟨61333, 63381, 2048, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_90 :
    ltS33_boxOk 6 ⟨63381, 65429, 2048, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_91 :
    ltS33_boxOk 6 ⟨65429, 69525, 2048, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_92 :
    ltS33_boxOk 6 ⟨69525, 73621, 2048, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_93 :
    ltS33_boxOk 6 ⟨73621, 77717, 2048, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_94 :
    ltS33_boxOk 6 ⟨77717, 81813, 2048, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_95 :
    ltS33_boxOk 6 ⟨81813, 85909, 2048, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_96 :
    ltS33_boxOk 6 ⟨85909, 90005, 2048, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_97 :
    ltS33_boxOk 6 ⟨90005, 94101, 2048, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_98 :
    ltS33_boxOk 6 ⟨94101, 98197, 2048, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_99 :
    ltS33_boxOk 6 ⟨98197, 102293, 2048, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_100 :
    ltS33_boxOk 6 ⟨102293, 106389, 2048, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_101 :
    ltS33_boxOk 6 ⟨106389, 110485, 2048, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_102 :
    ltS33_boxOk 6 ⟨110485, 114581, 2048, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_103 :
    ltS33_boxOk 6 ⟨114581, 118677, 2048, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_104 :
    ltS33_boxOk 6 ⟨118677, 126869, 2048, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_105 :
    ltS33_boxOk 6 ⟨126869, 135061, 2048, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_106 :
    ltS33_boxOk 6 ⟨270122, 282517, 4096, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_107 :
    ltS33_boxOk 6 ⟨282517, 294912, 4096, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS33_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      6 72 1
      23957 2048 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      6 72 1
      7 1 (ltS33_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_59 <|
  hr
private theorem ltS33_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      6 72 1
      23957 2048 ltS33_sp6_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS33_sp6_107 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS33_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS33_m11 ltS33_m11Col ltS33_hsI
      6 72 1
      7 1 ltS33_sp6_boxes = true :=
  ltS33_sp6_ok_s0 <|
  ltS33_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
