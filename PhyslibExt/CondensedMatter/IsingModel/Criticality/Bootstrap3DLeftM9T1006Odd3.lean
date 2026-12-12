/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Core

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.403,1.4035]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t10_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_06_od3_0 :
    m9t10_06_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_1 :
    m9t10_06_odBoxOk 3
      ⟨257, 259, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_2 :
    m9t10_06_odBoxOk 3
      ⟨259, 263, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_3 :
    m9t10_06_odBoxOk 3
      ⟨263, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_4 :
    m9t10_06_odBoxOk 3
      ⟨267, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_5 :
    m9t10_06_odBoxOk 3
      ⟨271, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_6 :
    m9t10_06_odBoxOk 3
      ⟨275, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_7 :
    m9t10_06_odBoxOk 3
      ⟨279, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_8 :
    m9t10_06_odBoxOk 3
      ⟨283, 285, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_9 :
    m9t10_06_odBoxOk 3
      ⟨285, 287, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_10 :
    m9t10_06_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_11 :
    m9t10_06_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_12 :
    m9t10_06_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_13 :
    m9t10_06_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_14 :
    m9t10_06_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_15 :
    m9t10_06_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_16 :
    m9t10_06_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_17 :
    m9t10_06_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_18 :
    m9t10_06_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_19 :
    m9t10_06_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_20 :
    m9t10_06_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_21 :
    m9t10_06_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_22 :
    m9t10_06_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_23 :
    m9t10_06_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_24 :
    m9t10_06_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_25 :
    m9t10_06_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_26 :
    m9t10_06_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_27 :
    m9t10_06_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_28 :
    m9t10_06_odBoxOk 3
      ⟨301, 302, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_29 :
    m9t10_06_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_30 :
    m9t10_06_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_31 :
    m9t10_06_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_32 :
    m9t10_06_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_33 :
    m9t10_06_odBoxOk 3
      ⟨153, 154, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_34 :
    m9t10_06_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_35 :
    m9t10_06_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_36 :
    m9t10_06_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_37 :
    m9t10_06_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_38 :
    m9t10_06_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_39 :
    m9t10_06_odBoxOk 3
      ⟨159, 161, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_40 :
    m9t10_06_odBoxOk 3
      ⟨161, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_41 :
    m9t10_06_odBoxOk 3
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_42 :
    m9t10_06_odBoxOk 3
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_43 :
    m9t10_06_odBoxOk 3
      ⟨167, 169, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_44 :
    m9t10_06_odBoxOk 3
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_45 :
    m9t10_06_odBoxOk 3
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_46 :
    m9t10_06_odBoxOk 3
      ⟨173, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_47 :
    m9t10_06_odBoxOk 3
      ⟨177, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_48 :
    m9t10_06_odBoxOk 3
      ⟨181, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_49 :
    m9t10_06_odBoxOk 3
      ⟨185, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_50 :
    m9t10_06_odBoxOk 3
      ⟨189, 193, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_51 :
    m9t10_06_odBoxOk 3
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_52 :
    m9t10_06_odBoxOk 3
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_53 :
    m9t10_06_odBoxOk 3
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_54 :
    m9t10_06_odBoxOk 3
      ⟨205, 209, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_55 :
    m9t10_06_odBoxOk 3
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_56 :
    m9t10_06_odBoxOk 3
      ⟨213, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_57 :
    m9t10_06_odBoxOk 3
      ⟨221, 229, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_58 :
    m9t10_06_odBoxOk 3
      ⟨229, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_59 :
    m9t10_06_odBoxOk 3
      ⟨237, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_60 :
    m9t10_06_odBoxOk 3
      ⟨245, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_61 :
    m9t10_06_odBoxOk 3
      ⟨253, 261, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_62 :
    m9t10_06_odBoxOk 3
      ⟨261, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_63 :
    m9t10_06_odBoxOk 3
      ⟨269, 277, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_64 :
    m9t10_06_odBoxOk 3
      ⟨277, 285, 32, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_65 :
    m9t10_06_odBoxOk 3
      ⟨285, 293, 32, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_66 :
    m9t10_06_odBoxOk 3
      ⟨293, 301, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_67 :
    m9t10_06_odBoxOk 3
      ⟨301, 309, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_68 :
    m9t10_06_odBoxOk 3
      ⟨309, 317, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_69 :
    m9t10_06_odBoxOk 3
      ⟨317, 325, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_70 :
    m9t10_06_odBoxOk 3
      ⟨325, 333, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_71 :
    m9t10_06_odBoxOk 3
      ⟨333, 341, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_72 :
    m9t10_06_odBoxOk 3
      ⟨341, 357, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_73 :
    m9t10_06_odBoxOk 3
      ⟨357, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_74 :
    m9t10_06_odBoxOk 3
      ⟨373, 389, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_75 :
    m9t10_06_odBoxOk 3
      ⟨389, 405, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_76 :
    m9t10_06_odBoxOk 3
      ⟨405, 421, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_77 :
    m9t10_06_odBoxOk 3
      ⟨421, 437, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_78 :
    m9t10_06_odBoxOk 3
      ⟨437, 453, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_79 :
    m9t10_06_odBoxOk 3
      ⟨453, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_80 :
    m9t10_06_odBoxOk 3
      ⟨469, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_81 :
    m9t10_06_odBoxOk 3
      ⟨485, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_82 :
    m9t10_06_odBoxOk 3
      ⟨501, 517, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_83 :
    m9t10_06_odBoxOk 3
      ⟨517, 549, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_84 :
    m9t10_06_odBoxOk 3
      ⟨549, 581, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_85 :
    m9t10_06_odBoxOk 3
      ⟨581, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_86 :
    m9t10_06_odBoxOk 3
      ⟨613, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_87 :
    m9t10_06_odBoxOk 3
      ⟨645, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_88 :
    m9t10_06_odBoxOk 3
      ⟨677, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_89 :
    m9t10_06_odBoxOk 3
      ⟨709, 741, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_90 :
    m9t10_06_odBoxOk 3
      ⟨741, 773, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_91 :
    m9t10_06_odBoxOk 3
      ⟨773, 837, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_92 :
    m9t10_06_odBoxOk 3
      ⟨837, 901, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_93 :
    m9t10_06_odBoxOk 3
      ⟨901, 965, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_94 :
    m9t10_06_odBoxOk 3
      ⟨965, 1029, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_95 :
    m9t10_06_odBoxOk 3
      ⟨1029, 1093, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_96 :
    m9t10_06_odBoxOk 3
      ⟨1093, 1157, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_97 :
    m9t10_06_odBoxOk 3
      ⟨1157, 1221, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_98 :
    m9t10_06_odBoxOk 3
      ⟨1221, 1285, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_99 :
    m9t10_06_odBoxOk 3
      ⟨1285, 1413, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_100 :
    m9t10_06_odBoxOk 3
      ⟨1413, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 3
      48 1
      245 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 3
      48 1
      4 1 (m9t10_06_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_59 <|
  hr
private theorem m9t10_06_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 3
      48 1
      245 32 m9t10_06_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od3_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_06_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 3
      48 1
      4 1 m9t10_06_od3_boxes = true :=
  m9t10_06_od3_ok_s0 <|
  m9t10_06_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
