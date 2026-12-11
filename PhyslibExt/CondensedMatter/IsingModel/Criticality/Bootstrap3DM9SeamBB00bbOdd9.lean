/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00bbCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.517]x[1.373,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9sbb_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00bb_od9_0 :
    m9sbb_00bb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_1 :
    m9sbb_00bb_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_2 :
    m9sbb_00bb_odBoxOk 9
      ⟨162, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_3 :
    m9sbb_00bb_odBoxOk 9
      ⟨163, 164, 16, 38, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_4 :
    m9sbb_00bb_odBoxOk 9
      ⟨328, 329, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_5 :
    m9sbb_00bb_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_6 :
    m9sbb_00bb_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_7 :
    m9sbb_00bb_odBoxOk 9
      ⟨331, 332, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_8 :
    m9sbb_00bb_odBoxOk 9
      ⟨664, 665, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_9 :
    m9sbb_00bb_odBoxOk 9
      ⟨665, 666, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_10 :
    m9sbb_00bb_odBoxOk 9
      ⟨666, 667, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_11 :
    m9sbb_00bb_odBoxOk 9
      ⟨667, 668, 64, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_12 :
    m9sbb_00bb_odBoxOk 9
      ⟨668, 669, 64, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_13 :
    m9sbb_00bb_odBoxOk 9
      ⟨669, 670, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_14 :
    m9sbb_00bb_odBoxOk 9
      ⟨670, 671, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_15 :
    m9sbb_00bb_odBoxOk 9
      ⟨671, 672, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_16 :
    m9sbb_00bb_odBoxOk 9
      ⟨672, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_17 :
    m9sbb_00bb_odBoxOk 9
      ⟨673, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_18 :
    m9sbb_00bb_odBoxOk 9
      ⟨675, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_19 :
    m9sbb_00bb_odBoxOk 9
      ⟨677, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_20 :
    m9sbb_00bb_odBoxOk 9
      ⟨679, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_21 :
    m9sbb_00bb_odBoxOk 9
      ⟨681, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_22 :
    m9sbb_00bb_odBoxOk 9
      ⟨683, 687, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_23 :
    m9sbb_00bb_odBoxOk 9
      ⟨687, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_24 :
    m9sbb_00bb_odBoxOk 9
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_25 :
    m9sbb_00bb_odBoxOk 9
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_26 :
    m9sbb_00bb_odBoxOk 9
      ⟨699, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_27 :
    m9sbb_00bb_odBoxOk 9
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_28 :
    m9sbb_00bb_odBoxOk 9
      ⟨707, 715, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_29 :
    m9sbb_00bb_odBoxOk 9
      ⟨715, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_30 :
    m9sbb_00bb_odBoxOk 9
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_31 :
    m9sbb_00bb_odBoxOk 9
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_32 :
    m9sbb_00bb_odBoxOk 9
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_33 :
    m9sbb_00bb_odBoxOk 9
      ⟨747, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_34 :
    m9sbb_00bb_odBoxOk 9
      ⟨755, 763, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_35 :
    m9sbb_00bb_odBoxOk 9
      ⟨763, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_36 :
    m9sbb_00bb_odBoxOk 9
      ⟨771, 787, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_37 :
    m9sbb_00bb_odBoxOk 9
      ⟨787, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_38 :
    m9sbb_00bb_odBoxOk 9
      ⟨803, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_39 :
    m9sbb_00bb_odBoxOk 9
      ⟨819, 835, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_40 :
    m9sbb_00bb_odBoxOk 9
      ⟨835, 851, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_41 :
    m9sbb_00bb_odBoxOk 9
      ⟨851, 867, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_42 :
    m9sbb_00bb_odBoxOk 9
      ⟨867, 883, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_43 :
    m9sbb_00bb_odBoxOk 9
      ⟨883, 899, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_44 :
    m9sbb_00bb_odBoxOk 9
      ⟨899, 915, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_45 :
    m9sbb_00bb_odBoxOk 9
      ⟨915, 931, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_46 :
    m9sbb_00bb_odBoxOk 9
      ⟨931, 947, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_47 :
    m9sbb_00bb_odBoxOk 9
      ⟨947, 979, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_48 :
    m9sbb_00bb_odBoxOk 9
      ⟨979, 1011, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_49 :
    m9sbb_00bb_odBoxOk 9
      ⟨1011, 1043, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_50 :
    m9sbb_00bb_odBoxOk 9
      ⟨1043, 1075, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_51 :
    m9sbb_00bb_odBoxOk 9
      ⟨1075, 1107, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_52 :
    m9sbb_00bb_odBoxOk 9
      ⟨1107, 1139, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_53 :
    m9sbb_00bb_odBoxOk 9
      ⟨1139, 1171, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_54 :
    m9sbb_00bb_odBoxOk 9
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_55 :
    m9sbb_00bb_odBoxOk 9
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_56 :
    m9sbb_00bb_odBoxOk 9
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_57 :
    m9sbb_00bb_odBoxOk 9
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_58 :
    m9sbb_00bb_odBoxOk 9
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_59 :
    m9sbb_00bb_odBoxOk 9
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_60 :
    m9sbb_00bb_odBoxOk 9
      ⟨1363, 1395, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_61 :
    m9sbb_00bb_odBoxOk 9
      ⟨1395, 1459, 64, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_62 :
    m9sbb_00bb_odBoxOk 9
      ⟨1459, 1523, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_63 :
    m9sbb_00bb_odBoxOk 9
      ⟨1523, 1587, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_64 :
    m9sbb_00bb_odBoxOk 9
      ⟨1587, 1651, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_65 :
    m9sbb_00bb_odBoxOk 9
      ⟨1651, 1715, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_66 :
    m9sbb_00bb_odBoxOk 9
      ⟨1715, 1779, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_67 :
    m9sbb_00bb_odBoxOk 9
      ⟨1779, 1843, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_68 :
    m9sbb_00bb_odBoxOk 9
      ⟨1843, 1907, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_69 :
    m9sbb_00bb_odBoxOk 9
      ⟨1907, 1971, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_70 :
    m9sbb_00bb_odBoxOk 9
      ⟨1971, 2035, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_71 :
    m9sbb_00bb_odBoxOk 9
      ⟨2035, 2099, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_72 :
    m9sbb_00bb_odBoxOk 9
      ⟨2099, 2227, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_73 :
    m9sbb_00bb_odBoxOk 9
      ⟨2227, 2355, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_74 :
    m9sbb_00bb_odBoxOk 9
      ⟨2355, 2483, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_75 :
    m9sbb_00bb_odBoxOk 9
      ⟨2483, 2611, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_76 :
    m9sbb_00bb_odBoxOk 9
      ⟨2611, 2739, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_77 :
    m9sbb_00bb_odBoxOk 9
      ⟨2739, 2867, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od9_78 :
    m9sbb_00bb_odBoxOk 9
      ⟨2867, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9sbb_00bb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 9
      48 1 10 1 m9sbb_00bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od9_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
