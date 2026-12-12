/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1001Core

/-!
# Mixed Odd Chunk 0 for `[0.515,0.516]x[1.4025,1.403]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `m9t10_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_01_od0_0 :
    m9t10_01_odBoxOk 0
      ⟨12, 13, 4, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_1 :
    m9t10_01_odBoxOk 0
      ⟨13, 14, 4, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_2 :
    m9t10_01_odBoxOk 0
      ⟨14, 15, 4, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_3 :
    m9t10_01_odBoxOk 0
      ⟨15, 16, 4, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_4 :
    m9t10_01_odBoxOk 0
      ⟨16, 17, 4, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_5 :
    m9t10_01_odBoxOk 0
      ⟨17, 18, 4, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_6 :
    m9t10_01_odBoxOk 0
      ⟨18, 19, 4, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_7 :
    m9t10_01_odBoxOk 0
      ⟨19, 20, 4, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_8 :
    m9t10_01_odBoxOk 0
      ⟨20, 21, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_9 :
    m9t10_01_odBoxOk 0
      ⟨21, 22, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_10 :
    m9t10_01_odBoxOk 0
      ⟨22, 23, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_11 :
    m9t10_01_odBoxOk 0
      ⟨46, 47, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_12 :
    m9t10_01_odBoxOk 0
      ⟨47, 48, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_13 :
    m9t10_01_odBoxOk 0
      ⟨48, 49, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_14 :
    m9t10_01_odBoxOk 0
      ⟨49, 50, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_15 :
    m9t10_01_odBoxOk 0
      ⟨50, 51, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_16 :
    m9t10_01_odBoxOk 0
      ⟨51, 52, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_17 :
    m9t10_01_odBoxOk 0
      ⟨52, 53, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_18 :
    m9t10_01_odBoxOk 0
      ⟨53, 54, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_19 :
    m9t10_01_odBoxOk 0
      ⟨54, 55, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_20 :
    m9t10_01_odBoxOk 0
      ⟨55, 56, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_21 :
    m9t10_01_odBoxOk 0
      ⟨56, 57, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_22 :
    m9t10_01_odBoxOk 0
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_23 :
    m9t10_01_odBoxOk 0
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_24 :
    m9t10_01_odBoxOk 0
      ⟨116, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_25 :
    m9t10_01_odBoxOk 0
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_26 :
    m9t10_01_odBoxOk 0
      ⟨118, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_27 :
    m9t10_01_odBoxOk 0
      ⟨119, 120, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_28 :
    m9t10_01_odBoxOk 0
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_29 :
    m9t10_01_odBoxOk 0
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_30 :
    m9t10_01_odBoxOk 0
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_31 :
    m9t10_01_odBoxOk 0
      ⟨123, 124, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_32 :
    m9t10_01_odBoxOk 0
      ⟨124, 125, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_33 :
    m9t10_01_odBoxOk 0
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_34 :
    m9t10_01_odBoxOk 0
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_35 :
    m9t10_01_odBoxOk 0
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_36 :
    m9t10_01_odBoxOk 0
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_37 :
    m9t10_01_odBoxOk 0
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_38 :
    m9t10_01_odBoxOk 0
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_39 :
    m9t10_01_odBoxOk 0
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_40 :
    m9t10_01_odBoxOk 0
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_41 :
    m9t10_01_odBoxOk 0
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_42 :
    m9t10_01_odBoxOk 0
      ⟨259, 260, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_43 :
    m9t10_01_odBoxOk 0
      ⟨260, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_44 :
    m9t10_01_odBoxOk 0
      ⟨261, 262, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_45 :
    m9t10_01_odBoxOk 0
      ⟨131, 132, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_46 :
    m9t10_01_odBoxOk 0
      ⟨132, 133, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_47 :
    m9t10_01_odBoxOk 0
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_48 :
    m9t10_01_odBoxOk 0
      ⟨134, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_49 :
    m9t10_01_odBoxOk 0
      ⟨135, 136, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_50 :
    m9t10_01_odBoxOk 0
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_51 :
    m9t10_01_odBoxOk 0
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_52 :
    m9t10_01_odBoxOk 0
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_53 :
    m9t10_01_odBoxOk 0
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_54 :
    m9t10_01_odBoxOk 0
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_55 :
    m9t10_01_odBoxOk 0
      ⟨141, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_56 :
    m9t10_01_odBoxOk 0
      ⟨143, 145, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_57 :
    m9t10_01_odBoxOk 0
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_58 :
    m9t10_01_odBoxOk 0
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_59 :
    m9t10_01_odBoxOk 0
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_60 :
    m9t10_01_odBoxOk 0
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_61 :
    m9t10_01_odBoxOk 0
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_62 :
    m9t10_01_odBoxOk 0
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_63 :
    m9t10_01_odBoxOk 0
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_64 :
    m9t10_01_odBoxOk 0
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_65 :
    m9t10_01_odBoxOk 0
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_66 :
    m9t10_01_odBoxOk 0
      ⟨163, 167, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_67 :
    m9t10_01_odBoxOk 0
      ⟨167, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_68 :
    m9t10_01_odBoxOk 0
      ⟨171, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_69 :
    m9t10_01_odBoxOk 0
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_70 :
    m9t10_01_odBoxOk 0
      ⟨179, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_71 :
    m9t10_01_odBoxOk 0
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_72 :
    m9t10_01_odBoxOk 0
      ⟨187, 191, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_73 :
    m9t10_01_odBoxOk 0
      ⟨191, 195, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_74 :
    m9t10_01_odBoxOk 0
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_75 :
    m9t10_01_odBoxOk 0
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_76 :
    m9t10_01_odBoxOk 0
      ⟨203, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_77 :
    m9t10_01_odBoxOk 0
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_78 :
    m9t10_01_odBoxOk 0
      ⟨211, 219, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_79 :
    m9t10_01_odBoxOk 0
      ⟨219, 227, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_80 :
    m9t10_01_odBoxOk 0
      ⟨227, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_81 :
    m9t10_01_odBoxOk 0
      ⟨235, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_82 :
    m9t10_01_odBoxOk 0
      ⟨243, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_83 :
    m9t10_01_odBoxOk 0
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_84 :
    m9t10_01_odBoxOk 0
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_85 :
    m9t10_01_odBoxOk 0
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_86 :
    m9t10_01_odBoxOk 0
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_87 :
    m9t10_01_odBoxOk 0
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_88 :
    m9t10_01_odBoxOk 0
      ⟨291, 299, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_89 :
    m9t10_01_odBoxOk 0
      ⟨299, 307, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_90 :
    m9t10_01_odBoxOk 0
      ⟨307, 323, 16, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_91 :
    m9t10_01_odBoxOk 0
      ⟨323, 339, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_92 :
    m9t10_01_odBoxOk 0
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_93 :
    m9t10_01_odBoxOk 0
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_94 :
    m9t10_01_odBoxOk 0
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_95 :
    m9t10_01_odBoxOk 0
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_96 :
    m9t10_01_odBoxOk 0
      ⟨403, 419, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_97 :
    m9t10_01_odBoxOk 0
      ⟨419, 435, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_98 :
    m9t10_01_odBoxOk 0
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_99 :
    m9t10_01_odBoxOk 0
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_100 :
    m9t10_01_odBoxOk 0
      ⟨467, 483, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_101 :
    m9t10_01_odBoxOk 0
      ⟨483, 499, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_102 :
    m9t10_01_odBoxOk 0
      ⟨499, 515, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_103 :
    m9t10_01_odBoxOk 0
      ⟨515, 547, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_104 :
    m9t10_01_odBoxOk 0
      ⟨547, 579, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_105 :
    m9t10_01_odBoxOk 0
      ⟨579, 611, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_106 :
    m9t10_01_odBoxOk 0
      ⟨611, 643, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_107 :
    m9t10_01_odBoxOk 0
      ⟨643, 675, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_108 :
    m9t10_01_odBoxOk 0
      ⟨675, 707, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_109 :
    m9t10_01_odBoxOk 0
      ⟨1414, 1475, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_110 :
    m9t10_01_odBoxOk 0
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_01_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 0
      48 1
      151 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 0
      48 1
      3 1 (m9t10_01_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_59 <|
  hr
private theorem m9t10_01_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 0
      48 1
      151 16 m9t10_01_od0_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_01_od0_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_01_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_01_pPos m9t10_01_pNeg m9t10_01_pPosCol m9t10_01_pNegCol
      1030 1032 2805 2806 2000 0
      48 1
      3 1 m9t10_01_od0_boxes = true :=
  m9t10_01_od0_ok_s0 <|
  m9t10_01_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
