/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06L00baCore

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.516875]x[1.39425,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t06l_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06l_00ba_od7_0 :
    m9t06l_00ba_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_1 :
    m9t06l_00ba_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_2 :
    m9t06l_00ba_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_3 :
    m9t06l_00ba_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_4 :
    m9t06l_00ba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_5 :
    m9t06l_00ba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_6 :
    m9t06l_00ba_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_7 :
    m9t06l_00ba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_8 :
    m9t06l_00ba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_9 :
    m9t06l_00ba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_10 :
    m9t06l_00ba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_11 :
    m9t06l_00ba_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_12 :
    m9t06l_00ba_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_13 :
    m9t06l_00ba_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_14 :
    m9t06l_00ba_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_15 :
    m9t06l_00ba_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_16 :
    m9t06l_00ba_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_17 :
    m9t06l_00ba_odBoxOk 7
      ⟨564, 565, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_18 :
    m9t06l_00ba_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_19 :
    m9t06l_00ba_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_20 :
    m9t06l_00ba_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_21 :
    m9t06l_00ba_odBoxOk 7
      ⟨284, 285, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_22 :
    m9t06l_00ba_odBoxOk 7
      ⟨285, 286, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_23 :
    m9t06l_00ba_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_24 :
    m9t06l_00ba_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_25 :
    m9t06l_00ba_odBoxOk 7
      ⟨144, 145, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_26 :
    m9t06l_00ba_odBoxOk 7
      ⟨145, 146, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_27 :
    m9t06l_00ba_odBoxOk 7
      ⟨146, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_28 :
    m9t06l_00ba_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_29 :
    m9t06l_00ba_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_30 :
    m9t06l_00ba_odBoxOk 7
      ⟨149, 151, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_31 :
    m9t06l_00ba_odBoxOk 7
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_32 :
    m9t06l_00ba_odBoxOk 7
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_33 :
    m9t06l_00ba_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_34 :
    m9t06l_00ba_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_35 :
    m9t06l_00ba_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_36 :
    m9t06l_00ba_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_37 :
    m9t06l_00ba_odBoxOk 7
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_38 :
    m9t06l_00ba_odBoxOk 7
      ⟨165, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_39 :
    m9t06l_00ba_odBoxOk 7
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_40 :
    m9t06l_00ba_odBoxOk 7
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_41 :
    m9t06l_00ba_odBoxOk 7
      ⟨177, 181, 16, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_42 :
    m9t06l_00ba_odBoxOk 7
      ⟨181, 185, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_43 :
    m9t06l_00ba_odBoxOk 7
      ⟨185, 189, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_44 :
    m9t06l_00ba_odBoxOk 7
      ⟨189, 193, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_45 :
    m9t06l_00ba_odBoxOk 7
      ⟨193, 197, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_46 :
    m9t06l_00ba_odBoxOk 7
      ⟨197, 201, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_47 :
    m9t06l_00ba_odBoxOk 7
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_48 :
    m9t06l_00ba_odBoxOk 7
      ⟨205, 209, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_49 :
    m9t06l_00ba_odBoxOk 7
      ⟨209, 213, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_50 :
    m9t06l_00ba_odBoxOk 7
      ⟨213, 217, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_51 :
    m9t06l_00ba_odBoxOk 7
      ⟨217, 225, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_52 :
    m9t06l_00ba_odBoxOk 7
      ⟨225, 233, 16, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_53 :
    m9t06l_00ba_odBoxOk 7
      ⟨233, 241, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_54 :
    m9t06l_00ba_odBoxOk 7
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_55 :
    m9t06l_00ba_odBoxOk 7
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_56 :
    m9t06l_00ba_odBoxOk 7
      ⟨257, 265, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_57 :
    m9t06l_00ba_odBoxOk 7
      ⟨265, 273, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_58 :
    m9t06l_00ba_odBoxOk 7
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_59 :
    m9t06l_00ba_odBoxOk 7
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_60 :
    m9t06l_00ba_odBoxOk 7
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_61 :
    m9t06l_00ba_odBoxOk 7
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_62 :
    m9t06l_00ba_odBoxOk 7
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_63 :
    m9t06l_00ba_odBoxOk 7
      ⟨313, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_64 :
    m9t06l_00ba_odBoxOk 7
      ⟨321, 329, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_65 :
    m9t06l_00ba_odBoxOk 7
      ⟨329, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_66 :
    m9t06l_00ba_odBoxOk 7
      ⟨337, 345, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_67 :
    m9t06l_00ba_odBoxOk 7
      ⟨345, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_68 :
    m9t06l_00ba_odBoxOk 7
      ⟨353, 361, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_69 :
    m9t06l_00ba_odBoxOk 7
      ⟨361, 377, 16, 26, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_70 :
    m9t06l_00ba_odBoxOk 7
      ⟨377, 393, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_71 :
    m9t06l_00ba_odBoxOk 7
      ⟨393, 409, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_72 :
    m9t06l_00ba_odBoxOk 7
      ⟨409, 425, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_73 :
    m9t06l_00ba_odBoxOk 7
      ⟨425, 441, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_74 :
    m9t06l_00ba_odBoxOk 7
      ⟨441, 457, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_75 :
    m9t06l_00ba_odBoxOk 7
      ⟨457, 473, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_76 :
    m9t06l_00ba_odBoxOk 7
      ⟨473, 489, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_77 :
    m9t06l_00ba_odBoxOk 7
      ⟨489, 505, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_78 :
    m9t06l_00ba_odBoxOk 7
      ⟨505, 521, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_79 :
    m9t06l_00ba_odBoxOk 7
      ⟨521, 537, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_80 :
    m9t06l_00ba_odBoxOk 7
      ⟨537, 553, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_81 :
    m9t06l_00ba_odBoxOk 7
      ⟨553, 569, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_82 :
    m9t06l_00ba_odBoxOk 7
      ⟨569, 585, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_83 :
    m9t06l_00ba_odBoxOk 7
      ⟨585, 617, 16, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_84 :
    m9t06l_00ba_odBoxOk 7
      ⟨617, 649, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_85 :
    m9t06l_00ba_odBoxOk 7
      ⟨649, 681, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_86 :
    m9t06l_00ba_odBoxOk 7
      ⟨681, 713, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_87 :
    m9t06l_00ba_odBoxOk 7
      ⟨1426, 1481, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_88 :
    m9t06l_00ba_odBoxOk 7
      ⟨1481, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 7
      48 1
      289 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 7
      48 1
      8 1 (m9t06l_00ba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_59 <|
  hr
private theorem m9t06l_00ba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 7
      48 1
      289 16 m9t06l_00ba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od7_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06l_00ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 7
      48 1
      8 1 m9t06l_00ba_od7_boxes = true :=
  m9t06l_00ba_od7_ok_s0 <|
  m9t06l_00ba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
