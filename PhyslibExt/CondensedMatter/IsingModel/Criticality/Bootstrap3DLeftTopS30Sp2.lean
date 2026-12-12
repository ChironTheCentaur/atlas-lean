/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 2 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp6_0 :
    ltS30_boxOk 6 ⟨448, 449, 64, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_1 :
    ltS30_boxOk 6 ⟨449, 450, 64, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_2 :
    ltS30_boxOk 6 ⟨450, 451, 64, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_3 :
    ltS30_boxOk 6 ⟨451, 452, 64, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_4 :
    ltS30_boxOk 6 ⟨452, 453, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_5 :
    ltS30_boxOk 6 ⟨453, 454, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_6 :
    ltS30_boxOk 6 ⟨227, 228, 32, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_7 :
    ltS30_boxOk 6 ⟨228, 229, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_8 :
    ltS30_boxOk 6 ⟨229, 230, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_9 :
    ltS30_boxOk 6 ⟨230, 231, 32, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_10 :
    ltS30_boxOk 6 ⟨231, 232, 32, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_11 :
    ltS30_boxOk 6 ⟨116, 117, 16, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_12 :
    ltS30_boxOk 6 ⟨117, 118, 16, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_13 :
    ltS30_boxOk 6 ⟨118, 119, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_14 :
    ltS30_boxOk 6 ⟨119, 120, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_15 :
    ltS30_boxOk 6 ⟨120, 121, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_16 :
    ltS30_boxOk 6 ⟨121, 122, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_17 :
    ltS30_boxOk 6 ⟨122, 123, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_18 :
    ltS30_boxOk 6 ⟨123, 124, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_19 :
    ltS30_boxOk 6 ⟨124, 125, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_20 :
    ltS30_boxOk 6 ⟨125, 127, 16, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_21 :
    ltS30_boxOk 6 ⟨127, 129, 16, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_22 :
    ltS30_boxOk 6 ⟨129, 131, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_23 :
    ltS30_boxOk 6 ⟨131, 133, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_24 :
    ltS30_boxOk 6 ⟨133, 135, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_25 :
    ltS30_boxOk 6 ⟨135, 137, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_26 :
    ltS30_boxOk 6 ⟨137, 139, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_27 :
    ltS30_boxOk 6 ⟨139, 141, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_28 :
    ltS30_boxOk 6 ⟨141, 143, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_29 :
    ltS30_boxOk 6 ⟨143, 145, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_30 :
    ltS30_boxOk 6 ⟨145, 147, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_31 :
    ltS30_boxOk 6 ⟨147, 149, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_32 :
    ltS30_boxOk 6 ⟨149, 151, 16, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_33 :
    ltS30_boxOk 6 ⟨151, 153, 16, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_34 :
    ltS30_boxOk 6 ⟨153, 155, 16, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_35 :
    ltS30_boxOk 6 ⟨155, 157, 16, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_36 :
    ltS30_boxOk 6 ⟨157, 159, 16, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_37 :
    ltS30_boxOk 6 ⟨159, 161, 16, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_38 :
    ltS30_boxOk 6 ⟨161, 163, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_39 :
    ltS30_boxOk 6 ⟨163, 165, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_40 :
    ltS30_boxOk 6 ⟨165, 167, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_41 :
    ltS30_boxOk 6 ⟨167, 169, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_42 :
    ltS30_boxOk 6 ⟨169, 171, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_43 :
    ltS30_boxOk 6 ⟨171, 175, 16, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_44 :
    ltS30_boxOk 6 ⟨175, 179, 16, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_45 :
    ltS30_boxOk 6 ⟨179, 183, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_46 :
    ltS30_boxOk 6 ⟨183, 187, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_47 :
    ltS30_boxOk 6 ⟨187, 191, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_48 :
    ltS30_boxOk 6 ⟨191, 195, 16, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_49 :
    ltS30_boxOk 6 ⟨195, 199, 16, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_50 :
    ltS30_boxOk 6 ⟨199, 203, 16, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_51 :
    ltS30_boxOk 6 ⟨203, 207, 16, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_52 :
    ltS30_boxOk 6 ⟨207, 211, 16, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_53 :
    ltS30_boxOk 6 ⟨211, 215, 16, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_54 :
    ltS30_boxOk 6 ⟨215, 223, 16, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_55 :
    ltS30_boxOk 6 ⟨223, 231, 16, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_56 :
    ltS30_boxOk 6 ⟨231, 239, 16, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_57 :
    ltS30_boxOk 6 ⟨239, 247, 16, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_58 :
    ltS30_boxOk 6 ⟨247, 255, 16, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_59 :
    ltS30_boxOk 6 ⟨255, 263, 16, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_60 :
    ltS30_boxOk 6 ⟨263, 271, 16, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_61 :
    ltS30_boxOk 6 ⟨271, 279, 16, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_62 :
    ltS30_boxOk 6 ⟨279, 287, 16, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_63 :
    ltS30_boxOk 6 ⟨287, 295, 16, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_64 :
    ltS30_boxOk 6 ⟨295, 303, 16, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_65 :
    ltS30_boxOk 6 ⟨303, 319, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_66 :
    ltS30_boxOk 6 ⟨319, 335, 16, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_67 :
    ltS30_boxOk 6 ⟨335, 351, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_68 :
    ltS30_boxOk 6 ⟨351, 367, 16, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_69 :
    ltS30_boxOk 6 ⟨367, 383, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_70 :
    ltS30_boxOk 6 ⟨383, 399, 16, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_71 :
    ltS30_boxOk 6 ⟨399, 415, 16, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_72 :
    ltS30_boxOk 6 ⟨415, 431, 16, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_73 :
    ltS30_boxOk 6 ⟨431, 447, 16, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_74 :
    ltS30_boxOk 6 ⟨447, 463, 16, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_75 :
    ltS30_boxOk 6 ⟨463, 479, 16, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_76 :
    ltS30_boxOk 6 ⟨479, 495, 16, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_77 :
    ltS30_boxOk 6 ⟨495, 511, 16, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_78 :
    ltS30_boxOk 6 ⟨511, 543, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_79 :
    ltS30_boxOk 6 ⟨543, 575, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_80 :
    ltS30_boxOk 6 ⟨575, 607, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_81 :
    ltS30_boxOk 6 ⟨607, 639, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_82 :
    ltS30_boxOk 6 ⟨639, 671, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_83 :
    ltS30_boxOk 6 ⟨671, 703, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_84 :
    ltS30_boxOk 6 ⟨703, 735, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_85 :
    ltS30_boxOk 6 ⟨735, 767, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_86 :
    ltS30_boxOk 6 ⟨767, 799, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_87 :
    ltS30_boxOk 6 ⟨799, 831, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_88 :
    ltS30_boxOk 6 ⟨831, 863, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_89 :
    ltS30_boxOk 6 ⟨863, 895, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_90 :
    ltS30_boxOk 6 ⟨895, 927, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_91 :
    ltS30_boxOk 6 ⟨927, 991, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_92 :
    ltS30_boxOk 6 ⟨991, 1055, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_93 :
    ltS30_boxOk 6 ⟨2110, 2207, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_94 :
    ltS30_boxOk 6 ⟨2207, 2304, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      6 72 1
      263 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      6 72 1
      7 1 (ltS30_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_59 <|
  hr
private theorem ltS30_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      6 72 1
      263 16 ltS30_sp6_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp6_94 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS30_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      6 72 1
      7 1 ltS30_sp6_boxes = true :=
  ltS30_sp6_ok_s0 <|
  ltS30_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
