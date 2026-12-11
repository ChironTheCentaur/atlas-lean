/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1200Core

/-!
# Mixed Odd Chunk 1 for `[0.515,0.516]x[1.406,1.4065]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t12_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_00_od1_0 :
    m9t12_00_odBoxOk 1
      ⟨16, 17, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_1 :
    m9t12_00_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_2 :
    m9t12_00_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_3 :
    m9t12_00_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_4 :
    m9t12_00_odBoxOk 1
      ⟨40, 41, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_5 :
    m9t12_00_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_6 :
    m9t12_00_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_7 :
    m9t12_00_odBoxOk 1
      ⟨43, 44, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_8 :
    m9t12_00_odBoxOk 1
      ⟨44, 45, 16, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_9 :
    m9t12_00_odBoxOk 1
      ⟨45, 46, 16, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_10 :
    m9t12_00_odBoxOk 1
      ⟨92, 93, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_11 :
    m9t12_00_odBoxOk 1
      ⟨93, 94, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_12 :
    m9t12_00_odBoxOk 1
      ⟨94, 95, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_13 :
    m9t12_00_odBoxOk 1
      ⟨95, 96, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_14 :
    m9t12_00_odBoxOk 1
      ⟨96, 97, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_15 :
    m9t12_00_odBoxOk 1
      ⟨97, 98, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_16 :
    m9t12_00_odBoxOk 1
      ⟨98, 99, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_17 :
    m9t12_00_odBoxOk 1
      ⟨99, 100, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_18 :
    m9t12_00_odBoxOk 1
      ⟨100, 101, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_19 :
    m9t12_00_odBoxOk 1
      ⟨101, 102, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_20 :
    m9t12_00_odBoxOk 1
      ⟨204, 205, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_21 :
    m9t12_00_odBoxOk 1
      ⟨205, 206, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_22 :
    m9t12_00_odBoxOk 1
      ⟨206, 207, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_23 :
    m9t12_00_odBoxOk 1
      ⟨207, 208, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_24 :
    m9t12_00_odBoxOk 1
      ⟨208, 209, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_25 :
    m9t12_00_odBoxOk 1
      ⟨209, 210, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_26 :
    m9t12_00_odBoxOk 1
      ⟨210, 211, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_27 :
    m9t12_00_odBoxOk 1
      ⟨211, 213, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_28 :
    m9t12_00_odBoxOk 1
      ⟨213, 215, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_29 :
    m9t12_00_odBoxOk 1
      ⟨215, 217, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_30 :
    m9t12_00_odBoxOk 1
      ⟨217, 219, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_31 :
    m9t12_00_odBoxOk 1
      ⟨219, 221, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_32 :
    m9t12_00_odBoxOk 1
      ⟨221, 223, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_33 :
    m9t12_00_odBoxOk 1
      ⟨223, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_34 :
    m9t12_00_odBoxOk 1
      ⟨225, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_35 :
    m9t12_00_odBoxOk 1
      ⟨229, 233, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_36 :
    m9t12_00_odBoxOk 1
      ⟨233, 237, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_37 :
    m9t12_00_odBoxOk 1
      ⟨237, 241, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_38 :
    m9t12_00_odBoxOk 1
      ⟨241, 245, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_39 :
    m9t12_00_odBoxOk 1
      ⟨245, 249, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_40 :
    m9t12_00_odBoxOk 1
      ⟨249, 253, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_41 :
    m9t12_00_odBoxOk 1
      ⟨253, 257, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_42 :
    m9t12_00_odBoxOk 1
      ⟨257, 261, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_43 :
    m9t12_00_odBoxOk 1
      ⟨261, 269, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_44 :
    m9t12_00_odBoxOk 1
      ⟨269, 277, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_45 :
    m9t12_00_odBoxOk 1
      ⟨277, 285, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_46 :
    m9t12_00_odBoxOk 1
      ⟨285, 293, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_47 :
    m9t12_00_odBoxOk 1
      ⟨293, 301, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_48 :
    m9t12_00_odBoxOk 1
      ⟨301, 309, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_49 :
    m9t12_00_odBoxOk 1
      ⟨309, 317, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_50 :
    m9t12_00_odBoxOk 1
      ⟨317, 325, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_51 :
    m9t12_00_odBoxOk 1
      ⟨325, 333, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_52 :
    m9t12_00_odBoxOk 1
      ⟨333, 341, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_53 :
    m9t12_00_odBoxOk 1
      ⟨341, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_54 :
    m9t12_00_odBoxOk 1
      ⟨357, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_55 :
    m9t12_00_odBoxOk 1
      ⟨373, 389, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_56 :
    m9t12_00_odBoxOk 1
      ⟨389, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_57 :
    m9t12_00_odBoxOk 1
      ⟨405, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_58 :
    m9t12_00_odBoxOk 1
      ⟨421, 437, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_59 :
    m9t12_00_odBoxOk 1
      ⟨437, 453, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_60 :
    m9t12_00_odBoxOk 1
      ⟨453, 469, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_61 :
    m9t12_00_odBoxOk 1
      ⟨469, 485, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_62 :
    m9t12_00_odBoxOk 1
      ⟨485, 501, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_63 :
    m9t12_00_odBoxOk 1
      ⟨501, 517, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_64 :
    m9t12_00_odBoxOk 1
      ⟨517, 533, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_65 :
    m9t12_00_odBoxOk 1
      ⟨533, 549, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_66 :
    m9t12_00_odBoxOk 1
      ⟨549, 581, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_67 :
    m9t12_00_odBoxOk 1
      ⟨581, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_68 :
    m9t12_00_odBoxOk 1
      ⟨613, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_69 :
    m9t12_00_odBoxOk 1
      ⟨645, 677, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_70 :
    m9t12_00_odBoxOk 1
      ⟨677, 709, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_71 :
    m9t12_00_odBoxOk 1
      ⟨709, 741, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_72 :
    m9t12_00_odBoxOk 1
      ⟨741, 773, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_73 :
    m9t12_00_odBoxOk 1
      ⟨773, 805, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_74 :
    m9t12_00_odBoxOk 1
      ⟨805, 837, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_75 :
    m9t12_00_odBoxOk 1
      ⟨837, 869, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_76 :
    m9t12_00_odBoxOk 1
      ⟨869, 901, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_77 :
    m9t12_00_odBoxOk 1
      ⟨901, 933, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_78 :
    m9t12_00_odBoxOk 1
      ⟨933, 997, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_79 :
    m9t12_00_odBoxOk 1
      ⟨997, 1061, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_80 :
    m9t12_00_odBoxOk 1
      ⟨1061, 1125, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_81 :
    m9t12_00_odBoxOk 1
      ⟨1125, 1189, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_82 :
    m9t12_00_odBoxOk 1
      ⟨1189, 1253, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_83 :
    m9t12_00_odBoxOk 1
      ⟨1253, 1317, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_84 :
    m9t12_00_odBoxOk 1
      ⟨1317, 1381, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_85 :
    m9t12_00_odBoxOk 1
      ⟨1381, 1445, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_86 :
    m9t12_00_odBoxOk 1
      ⟨1445, 1509, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_87 :
    m9t12_00_odBoxOk 1
      ⟨1509, 1573, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_88 :
    m9t12_00_odBoxOk 1
      ⟨1573, 1701, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_89 :
    m9t12_00_odBoxOk 1
      ⟨1701, 1829, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_90 :
    m9t12_00_odBoxOk 1
      ⟨1829, 1957, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_91 :
    m9t12_00_odBoxOk 1
      ⟨1957, 2085, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_92 :
    m9t12_00_odBoxOk 1
      ⟨2085, 2213, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_93 :
    m9t12_00_odBoxOk 1
      ⟨2213, 2341, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_94 :
    m9t12_00_odBoxOk 1
      ⟨2341, 2469, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_95 :
    m9t12_00_odBoxOk 1
      ⟨2469, 2597, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_96 :
    m9t12_00_odBoxOk 1
      ⟨2597, 2725, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_97 :
    m9t12_00_odBoxOk 1
      ⟨2725, 2853, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_98 :
    m9t12_00_odBoxOk 1
      ⟨2853, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_00_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_00_pPos m9t12_00_pNeg m9t12_00_pPosCol m9t12_00_pNegCol
      1030 1032 2812 2813 2000 1
      48 1
      453 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_00_pPos m9t12_00_pNeg m9t12_00_pPosCol m9t12_00_pNegCol
      1030 1032 2812 2813 2000 1
      48 1
      2 1 (m9t12_00_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_59 <|
  hr
private theorem m9t12_00_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_00_pPos m9t12_00_pNeg m9t12_00_pPosCol m9t12_00_pNegCol
      1030 1032 2812 2813 2000 1
      48 1
      453 64 m9t12_00_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_00_od1_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t12_00_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_00_pPos m9t12_00_pNeg m9t12_00_pPosCol m9t12_00_pNegCol
      1030 1032 2812 2813 2000 1
      48 1
      2 1 m9t12_00_od1_boxes = true :=
  m9t12_00_od1_ok_s0 <|
  m9t12_00_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
