/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00baCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.517]x[1.3725,1.373]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9sbb_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00ba_od9_0 :
    m9sbb_00ba_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_1 :
    m9sbb_00ba_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_2 :
    m9sbb_00ba_odBoxOk 9
      ⟨162, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_3 :
    m9sbb_00ba_odBoxOk 9
      ⟨163, 164, 16, 38, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_4 :
    m9sbb_00ba_odBoxOk 9
      ⟨328, 329, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_5 :
    m9sbb_00ba_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_6 :
    m9sbb_00ba_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_7 :
    m9sbb_00ba_odBoxOk 9
      ⟨331, 332, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_8 :
    m9sbb_00ba_odBoxOk 9
      ⟨664, 665, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_9 :
    m9sbb_00ba_odBoxOk 9
      ⟨665, 666, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_10 :
    m9sbb_00ba_odBoxOk 9
      ⟨666, 667, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_11 :
    m9sbb_00ba_odBoxOk 9
      ⟨667, 668, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_12 :
    m9sbb_00ba_odBoxOk 9
      ⟨668, 669, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_13 :
    m9sbb_00ba_odBoxOk 9
      ⟨669, 670, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_14 :
    m9sbb_00ba_odBoxOk 9
      ⟨670, 671, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_15 :
    m9sbb_00ba_odBoxOk 9
      ⟨671, 672, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_16 :
    m9sbb_00ba_odBoxOk 9
      ⟨336, 337, 32, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_17 :
    m9sbb_00ba_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_18 :
    m9sbb_00ba_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_19 :
    m9sbb_00ba_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_20 :
    m9sbb_00ba_odBoxOk 9
      ⟨340, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_21 :
    m9sbb_00ba_odBoxOk 9
      ⟨341, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_22 :
    m9sbb_00ba_odBoxOk 9
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_23 :
    m9sbb_00ba_odBoxOk 9
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_24 :
    m9sbb_00ba_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_25 :
    m9sbb_00ba_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_26 :
    m9sbb_00ba_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_27 :
    m9sbb_00ba_odBoxOk 9
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_28 :
    m9sbb_00ba_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_29 :
    m9sbb_00ba_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_30 :
    m9sbb_00ba_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_31 :
    m9sbb_00ba_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_32 :
    m9sbb_00ba_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_33 :
    m9sbb_00ba_odBoxOk 9
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_34 :
    m9sbb_00ba_odBoxOk 9
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_35 :
    m9sbb_00ba_odBoxOk 9
      ⟨385, 393, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_36 :
    m9sbb_00ba_odBoxOk 9
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_37 :
    m9sbb_00ba_odBoxOk 9
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_38 :
    m9sbb_00ba_odBoxOk 9
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_39 :
    m9sbb_00ba_odBoxOk 9
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_40 :
    m9sbb_00ba_odBoxOk 9
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_41 :
    m9sbb_00ba_odBoxOk 9
      ⟨433, 441, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_42 :
    m9sbb_00ba_odBoxOk 9
      ⟨441, 449, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_43 :
    m9sbb_00ba_odBoxOk 9
      ⟨449, 457, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_44 :
    m9sbb_00ba_odBoxOk 9
      ⟨457, 465, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_45 :
    m9sbb_00ba_odBoxOk 9
      ⟨465, 473, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_46 :
    m9sbb_00ba_odBoxOk 9
      ⟨473, 489, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_47 :
    m9sbb_00ba_odBoxOk 9
      ⟨489, 505, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_48 :
    m9sbb_00ba_odBoxOk 9
      ⟨505, 521, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_49 :
    m9sbb_00ba_odBoxOk 9
      ⟨521, 537, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_50 :
    m9sbb_00ba_odBoxOk 9
      ⟨537, 553, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_51 :
    m9sbb_00ba_odBoxOk 9
      ⟨553, 569, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_52 :
    m9sbb_00ba_odBoxOk 9
      ⟨569, 585, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_53 :
    m9sbb_00ba_odBoxOk 9
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_54 :
    m9sbb_00ba_odBoxOk 9
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_55 :
    m9sbb_00ba_odBoxOk 9
      ⟨617, 633, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_56 :
    m9sbb_00ba_odBoxOk 9
      ⟨633, 649, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_57 :
    m9sbb_00ba_odBoxOk 9
      ⟨649, 665, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_58 :
    m9sbb_00ba_odBoxOk 9
      ⟨665, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_59 :
    m9sbb_00ba_odBoxOk 9
      ⟨681, 697, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_60 :
    m9sbb_00ba_odBoxOk 9
      ⟨697, 729, 32, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_61 :
    m9sbb_00ba_odBoxOk 9
      ⟨729, 761, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_62 :
    m9sbb_00ba_odBoxOk 9
      ⟨761, 793, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_63 :
    m9sbb_00ba_odBoxOk 9
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_64 :
    m9sbb_00ba_odBoxOk 9
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_65 :
    m9sbb_00ba_odBoxOk 9
      ⟨857, 889, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_66 :
    m9sbb_00ba_odBoxOk 9
      ⟨889, 921, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_67 :
    m9sbb_00ba_odBoxOk 9
      ⟨921, 953, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_68 :
    m9sbb_00ba_odBoxOk 9
      ⟨953, 985, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_69 :
    m9sbb_00ba_odBoxOk 9
      ⟨985, 1017, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_70 :
    m9sbb_00ba_odBoxOk 9
      ⟨1017, 1049, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_71 :
    m9sbb_00ba_odBoxOk 9
      ⟨1049, 1113, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_72 :
    m9sbb_00ba_odBoxOk 9
      ⟨1113, 1177, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_73 :
    m9sbb_00ba_odBoxOk 9
      ⟨1177, 1241, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_74 :
    m9sbb_00ba_odBoxOk 9
      ⟨1241, 1305, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_75 :
    m9sbb_00ba_odBoxOk 9
      ⟨1305, 1369, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_76 :
    m9sbb_00ba_odBoxOk 9
      ⟨1369, 1433, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od9_77 :
    m9sbb_00ba_odBoxOk 9
      ⟨1433, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9sbb_00ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 9
      48 1 10 1 m9sbb_00ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od9_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
