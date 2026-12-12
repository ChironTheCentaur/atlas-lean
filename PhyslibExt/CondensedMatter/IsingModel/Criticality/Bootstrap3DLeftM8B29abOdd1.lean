/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B29abCore

/-!
# Mixed Odd Chunk 1 for `[0.516,0.517]x[1.34625,1.3475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8b_29ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_29ab_od1_0 :
    m8b_29ab_odBoxOk 1
      ⟨64, 65, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_1 :
    m8b_29ab_odBoxOk 1
      ⟨65, 67, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_2 :
    m8b_29ab_odBoxOk 1
      ⟨67, 71, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_3 :
    m8b_29ab_odBoxOk 1
      ⟨71, 75, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_4 :
    m8b_29ab_odBoxOk 1
      ⟨75, 79, 32, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_5 :
    m8b_29ab_odBoxOk 1
      ⟨79, 83, 32, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_6 :
    m8b_29ab_odBoxOk 1
      ⟨83, 87, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_7 :
    m8b_29ab_odBoxOk 1
      ⟨87, 91, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_8 :
    m8b_29ab_odBoxOk 1
      ⟨91, 95, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_9 :
    m8b_29ab_odBoxOk 1
      ⟨95, 99, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_10 :
    m8b_29ab_odBoxOk 1
      ⟨99, 103, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_11 :
    m8b_29ab_odBoxOk 1
      ⟨103, 107, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_12 :
    m8b_29ab_odBoxOk 1
      ⟨107, 111, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_13 :
    m8b_29ab_odBoxOk 1
      ⟨111, 115, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_14 :
    m8b_29ab_odBoxOk 1
      ⟨115, 119, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_15 :
    m8b_29ab_odBoxOk 1
      ⟨119, 123, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_16 :
    m8b_29ab_odBoxOk 1
      ⟨123, 127, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_17 :
    m8b_29ab_odBoxOk 1
      ⟨127, 131, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_18 :
    m8b_29ab_odBoxOk 1
      ⟨131, 135, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_19 :
    m8b_29ab_odBoxOk 1
      ⟨135, 139, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_20 :
    m8b_29ab_odBoxOk 1
      ⟨139, 143, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_21 :
    m8b_29ab_odBoxOk 1
      ⟨143, 147, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_22 :
    m8b_29ab_odBoxOk 1
      ⟨147, 151, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_23 :
    m8b_29ab_odBoxOk 1
      ⟨151, 155, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_24 :
    m8b_29ab_odBoxOk 1
      ⟨155, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_25 :
    m8b_29ab_odBoxOk 1
      ⟨159, 163, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_26 :
    m8b_29ab_odBoxOk 1
      ⟨163, 165, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_27 :
    m8b_29ab_odBoxOk 1
      ⟨165, 167, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_28 :
    m8b_29ab_odBoxOk 1
      ⟨167, 169, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_29 :
    m8b_29ab_odBoxOk 1
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_30 :
    m8b_29ab_odBoxOk 1
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_31 :
    m8b_29ab_odBoxOk 1
      ⟨173, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_32 :
    m8b_29ab_odBoxOk 1
      ⟨177, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_33 :
    m8b_29ab_odBoxOk 1
      ⟨181, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_34 :
    m8b_29ab_odBoxOk 1
      ⟨185, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_35 :
    m8b_29ab_odBoxOk 1
      ⟨189, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_36 :
    m8b_29ab_odBoxOk 1
      ⟨193, 197, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_37 :
    m8b_29ab_odBoxOk 1
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_38 :
    m8b_29ab_odBoxOk 1
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_39 :
    m8b_29ab_odBoxOk 1
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_40 :
    m8b_29ab_odBoxOk 1
      ⟨209, 213, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_41 :
    m8b_29ab_odBoxOk 1
      ⟨213, 217, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_42 :
    m8b_29ab_odBoxOk 1
      ⟨217, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_43 :
    m8b_29ab_odBoxOk 1
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_44 :
    m8b_29ab_odBoxOk 1
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_45 :
    m8b_29ab_odBoxOk 1
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_46 :
    m8b_29ab_odBoxOk 1
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_47 :
    m8b_29ab_odBoxOk 1
      ⟨237, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_48 :
    m8b_29ab_odBoxOk 1
      ⟨245, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_49 :
    m8b_29ab_odBoxOk 1
      ⟨253, 261, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_50 :
    m8b_29ab_odBoxOk 1
      ⟨261, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_51 :
    m8b_29ab_odBoxOk 1
      ⟨269, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_52 :
    m8b_29ab_odBoxOk 1
      ⟨277, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_53 :
    m8b_29ab_odBoxOk 1
      ⟨285, 293, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_54 :
    m8b_29ab_odBoxOk 1
      ⟨293, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_55 :
    m8b_29ab_odBoxOk 1
      ⟨301, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_56 :
    m8b_29ab_odBoxOk 1
      ⟨309, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_57 :
    m8b_29ab_odBoxOk 1
      ⟨317, 325, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_58 :
    m8b_29ab_odBoxOk 1
      ⟨325, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_59 :
    m8b_29ab_odBoxOk 1
      ⟨333, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_60 :
    m8b_29ab_odBoxOk 1
      ⟨341, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_61 :
    m8b_29ab_odBoxOk 1
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_62 :
    m8b_29ab_odBoxOk 1
      ⟨357, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_63 :
    m8b_29ab_odBoxOk 1
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_64 :
    m8b_29ab_odBoxOk 1
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_65 :
    m8b_29ab_odBoxOk 1
      ⟨381, 389, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_66 :
    m8b_29ab_odBoxOk 1
      ⟨389, 397, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_67 :
    m8b_29ab_odBoxOk 1
      ⟨397, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_68 :
    m8b_29ab_odBoxOk 1
      ⟨405, 421, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_69 :
    m8b_29ab_odBoxOk 1
      ⟨421, 437, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_70 :
    m8b_29ab_odBoxOk 1
      ⟨437, 453, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_71 :
    m8b_29ab_odBoxOk 1
      ⟨453, 469, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_72 :
    m8b_29ab_odBoxOk 1
      ⟨469, 485, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_73 :
    m8b_29ab_odBoxOk 1
      ⟨485, 501, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_74 :
    m8b_29ab_odBoxOk 1
      ⟨501, 517, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_75 :
    m8b_29ab_odBoxOk 1
      ⟨517, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_76 :
    m8b_29ab_odBoxOk 1
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_77 :
    m8b_29ab_odBoxOk 1
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_78 :
    m8b_29ab_odBoxOk 1
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_79 :
    m8b_29ab_odBoxOk 1
      ⟨581, 613, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_80 :
    m8b_29ab_odBoxOk 1
      ⟨613, 645, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_81 :
    m8b_29ab_odBoxOk 1
      ⟨645, 677, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_82 :
    m8b_29ab_odBoxOk 1
      ⟨677, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_83 :
    m8b_29ab_odBoxOk 1
      ⟨709, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_84 :
    m8b_29ab_odBoxOk 1
      ⟨741, 773, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_85 :
    m8b_29ab_odBoxOk 1
      ⟨773, 805, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_86 :
    m8b_29ab_odBoxOk 1
      ⟨805, 837, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_87 :
    m8b_29ab_odBoxOk 1
      ⟨837, 869, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_88 :
    m8b_29ab_odBoxOk 1
      ⟨869, 901, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_89 :
    m8b_29ab_odBoxOk 1
      ⟨901, 965, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_90 :
    m8b_29ab_odBoxOk 1
      ⟨965, 1029, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_91 :
    m8b_29ab_odBoxOk 1
      ⟨1029, 1093, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_92 :
    m8b_29ab_odBoxOk 1
      ⟨1093, 1157, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_93 :
    m8b_29ab_odBoxOk 1
      ⟨1157, 1221, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_94 :
    m8b_29ab_odBoxOk 1
      ⟨1221, 1285, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_95 :
    m8b_29ab_odBoxOk 1
      ⟨1285, 1349, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_96 :
    m8b_29ab_odBoxOk 1
      ⟨1349, 1413, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_97 :
    m8b_29ab_odBoxOk 1
      ⟨2826, 2949, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_98 :
    m8b_29ab_odBoxOk 1
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ab_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 1
      48 1
      341 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 1
      48 1
      2 1 (m8b_29ab_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_59 <|
  hr
private theorem m8b_29ab_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 1
      48 1
      341 32 m8b_29ab_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ab_od1_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_29ab_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ab_pPos m8b_29ab_pNeg m8b_29ab_pPosCol m8b_29ab_pNegCol
      2064 2068 5385 5390 4000 1
      48 1
      2 1 m8b_29ab_od1_boxes = true :=
  m8b_29ab_od1_ok_s0 <|
  m8b_29ab_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
