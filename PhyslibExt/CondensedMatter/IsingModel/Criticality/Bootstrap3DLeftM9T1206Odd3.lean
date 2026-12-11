/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1206Core

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.407,1.4075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t12_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_06_od3_0 :
    m9t12_06_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_1 :
    m9t12_06_odBoxOk 3
      ⟨129, 131, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_2 :
    m9t12_06_odBoxOk 3
      ⟨131, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_3 :
    m9t12_06_odBoxOk 3
      ⟨133, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_4 :
    m9t12_06_odBoxOk 3
      ⟨135, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_5 :
    m9t12_06_odBoxOk 3
      ⟨137, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_6 :
    m9t12_06_odBoxOk 3
      ⟨139, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_7 :
    m9t12_06_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_8 :
    m9t12_06_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_9 :
    m9t12_06_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_10 :
    m9t12_06_odBoxOk 3
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_11 :
    m9t12_06_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_12 :
    m9t12_06_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_13 :
    m9t12_06_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_14 :
    m9t12_06_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_15 :
    m9t12_06_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_16 :
    m9t12_06_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_17 :
    m9t12_06_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_18 :
    m9t12_06_odBoxOk 3
      ⟨296, 297, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_19 :
    m9t12_06_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_20 :
    m9t12_06_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_21 :
    m9t12_06_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_22 :
    m9t12_06_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_23 :
    m9t12_06_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_24 :
    m9t12_06_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_25 :
    m9t12_06_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_26 :
    m9t12_06_odBoxOk 3
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_27 :
    m9t12_06_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_28 :
    m9t12_06_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_29 :
    m9t12_06_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_30 :
    m9t12_06_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_31 :
    m9t12_06_odBoxOk 3
      ⟨611, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_32 :
    m9t12_06_odBoxOk 3
      ⟨615, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_33 :
    m9t12_06_odBoxOk 3
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_34 :
    m9t12_06_odBoxOk 3
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_35 :
    m9t12_06_odBoxOk 3
      ⟨627, 631, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_36 :
    m9t12_06_odBoxOk 3
      ⟨631, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_37 :
    m9t12_06_odBoxOk 3
      ⟨639, 647, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_38 :
    m9t12_06_odBoxOk 3
      ⟨647, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_39 :
    m9t12_06_odBoxOk 3
      ⟨655, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_40 :
    m9t12_06_odBoxOk 3
      ⟨663, 671, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_41 :
    m9t12_06_odBoxOk 3
      ⟨671, 679, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_42 :
    m9t12_06_odBoxOk 3
      ⟨679, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_43 :
    m9t12_06_odBoxOk 3
      ⟨695, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_44 :
    m9t12_06_odBoxOk 3
      ⟨711, 727, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_45 :
    m9t12_06_odBoxOk 3
      ⟨727, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_46 :
    m9t12_06_odBoxOk 3
      ⟨743, 759, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_47 :
    m9t12_06_odBoxOk 3
      ⟨759, 775, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_48 :
    m9t12_06_odBoxOk 3
      ⟨775, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_49 :
    m9t12_06_odBoxOk 3
      ⟨791, 807, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_50 :
    m9t12_06_odBoxOk 3
      ⟨807, 823, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_51 :
    m9t12_06_odBoxOk 3
      ⟨823, 839, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_52 :
    m9t12_06_odBoxOk 3
      ⟨839, 871, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_53 :
    m9t12_06_odBoxOk 3
      ⟨871, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_54 :
    m9t12_06_odBoxOk 3
      ⟨903, 935, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_55 :
    m9t12_06_odBoxOk 3
      ⟨935, 967, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_56 :
    m9t12_06_odBoxOk 3
      ⟨967, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_57 :
    m9t12_06_odBoxOk 3
      ⟨999, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_58 :
    m9t12_06_odBoxOk 3
      ⟨1031, 1063, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_59 :
    m9t12_06_odBoxOk 3
      ⟨1063, 1095, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_60 :
    m9t12_06_odBoxOk 3
      ⟨1095, 1127, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_61 :
    m9t12_06_odBoxOk 3
      ⟨1127, 1159, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_62 :
    m9t12_06_odBoxOk 3
      ⟨1159, 1191, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_63 :
    m9t12_06_odBoxOk 3
      ⟨1191, 1223, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_64 :
    m9t12_06_odBoxOk 3
      ⟨1223, 1255, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_65 :
    m9t12_06_odBoxOk 3
      ⟨1255, 1319, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_66 :
    m9t12_06_odBoxOk 3
      ⟨1319, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_67 :
    m9t12_06_odBoxOk 3
      ⟨1383, 1447, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_68 :
    m9t12_06_odBoxOk 3
      ⟨1447, 1511, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_69 :
    m9t12_06_odBoxOk 3
      ⟨1511, 1575, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_70 :
    m9t12_06_odBoxOk 3
      ⟨1575, 1639, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_71 :
    m9t12_06_odBoxOk 3
      ⟨1639, 1703, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_72 :
    m9t12_06_odBoxOk 3
      ⟨1703, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_73 :
    m9t12_06_odBoxOk 3
      ⟨1767, 1831, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_74 :
    m9t12_06_odBoxOk 3
      ⟨1831, 1895, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_75 :
    m9t12_06_odBoxOk 3
      ⟨1895, 1959, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_76 :
    m9t12_06_odBoxOk 3
      ⟨1959, 2087, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_77 :
    m9t12_06_odBoxOk 3
      ⟨2087, 2215, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_78 :
    m9t12_06_odBoxOk 3
      ⟨2215, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_79 :
    m9t12_06_odBoxOk 3
      ⟨2343, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_80 :
    m9t12_06_odBoxOk 3
      ⟨2471, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_81 :
    m9t12_06_odBoxOk 3
      ⟨2599, 2727, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_82 :
    m9t12_06_odBoxOk 3
      ⟨2727, 2855, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_83 :
    m9t12_06_odBoxOk 3
      ⟨2855, 2983, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_84 :
    m9t12_06_odBoxOk 3
      ⟨2983, 3111, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_85 :
    m9t12_06_odBoxOk 3
      ⟨3111, 3239, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_86 :
    m9t12_06_odBoxOk 3
      ⟨3239, 3495, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_87 :
    m9t12_06_odBoxOk 3
      ⟨3495, 3751, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_88 :
    m9t12_06_odBoxOk 3
      ⟨3751, 4007, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_89 :
    m9t12_06_odBoxOk 3
      ⟨4007, 4263, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_90 :
    m9t12_06_odBoxOk 3
      ⟨4263, 4519, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_91 :
    m9t12_06_odBoxOk 3
      ⟨4519, 4775, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_92 :
    m9t12_06_odBoxOk 3
      ⟨4775, 5031, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_93 :
    m9t12_06_odBoxOk 3
      ⟨5031, 5287, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_94 :
    m9t12_06_odBoxOk 3
      ⟨5287, 5543, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_95 :
    m9t12_06_odBoxOk 3
      ⟨5543, 6055, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_96 :
    m9t12_06_odBoxOk 3
      ⟨6055, 6144, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_06_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 3
      48 1
      1095 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 3
      48 1
      4 1 (m9t12_06_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_59 <|
  hr
private theorem m9t12_06_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 3
      48 1
      1095 128 m9t12_06_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_06_od3_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t12_06_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_06_pPos m9t12_06_pNeg m9t12_06_pPosCol m9t12_06_pNegCol
      1032 1034 2814 2815 2000 3
      48 1
      4 1 m9t12_06_od3_boxes = true :=
  m9t12_06_od3_ok_s0 <|
  m9t12_06_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
