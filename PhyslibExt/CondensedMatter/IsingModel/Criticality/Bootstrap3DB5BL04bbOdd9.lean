/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04bbCore

/-!
# Mixed Odd Chunk 9 for `[0.51805,0.5184]x[1.383969,1.384437]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b5bl_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bb_od9_0 :
    b5bl_04bb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_1 :
    b5bl_04bb_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_2 :
    b5bl_04bb_odBoxOk 9
      ⟨162, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_3 :
    b5bl_04bb_odBoxOk 9
      ⟨326, 327, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_4 :
    b5bl_04bb_odBoxOk 9
      ⟨327, 328, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_5 :
    b5bl_04bb_odBoxOk 9
      ⟨328, 329, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_6 :
    b5bl_04bb_odBoxOk 9
      ⟨329, 330, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_7 :
    b5bl_04bb_odBoxOk 9
      ⟨660, 661, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_8 :
    b5bl_04bb_odBoxOk 9
      ⟨661, 662, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_9 :
    b5bl_04bb_odBoxOk 9
      ⟨662, 663, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_10 :
    b5bl_04bb_odBoxOk 9
      ⟨663, 664, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_11 :
    b5bl_04bb_odBoxOk 9
      ⟨664, 665, 64, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_12 :
    b5bl_04bb_odBoxOk 9
      ⟨665, 666, 64, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_13 :
    b5bl_04bb_odBoxOk 9
      ⟨666, 667, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_14 :
    b5bl_04bb_odBoxOk 9
      ⟨667, 668, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_15 :
    b5bl_04bb_odBoxOk 9
      ⟨668, 669, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_16 :
    b5bl_04bb_odBoxOk 9
      ⟨669, 671, 64, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_17 :
    b5bl_04bb_odBoxOk 9
      ⟨671, 673, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_18 :
    b5bl_04bb_odBoxOk 9
      ⟨673, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_19 :
    b5bl_04bb_odBoxOk 9
      ⟨675, 677, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_20 :
    b5bl_04bb_odBoxOk 9
      ⟨677, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_21 :
    b5bl_04bb_odBoxOk 9
      ⟨679, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_22 :
    b5bl_04bb_odBoxOk 9
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_23 :
    b5bl_04bb_odBoxOk 9
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_24 :
    b5bl_04bb_odBoxOk 9
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_25 :
    b5bl_04bb_odBoxOk 9
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_26 :
    b5bl_04bb_odBoxOk 9
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_27 :
    b5bl_04bb_odBoxOk 9
      ⟨703, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_28 :
    b5bl_04bb_odBoxOk 9
      ⟨711, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_29 :
    b5bl_04bb_odBoxOk 9
      ⟨719, 727, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_30 :
    b5bl_04bb_odBoxOk 9
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_31 :
    b5bl_04bb_odBoxOk 9
      ⟨735, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_32 :
    b5bl_04bb_odBoxOk 9
      ⟨743, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_33 :
    b5bl_04bb_odBoxOk 9
      ⟨751, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_34 :
    b5bl_04bb_odBoxOk 9
      ⟨759, 775, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_35 :
    b5bl_04bb_odBoxOk 9
      ⟨775, 791, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_36 :
    b5bl_04bb_odBoxOk 9
      ⟨791, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_37 :
    b5bl_04bb_odBoxOk 9
      ⟨807, 823, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_38 :
    b5bl_04bb_odBoxOk 9
      ⟨823, 839, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_39 :
    b5bl_04bb_odBoxOk 9
      ⟨839, 855, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_40 :
    b5bl_04bb_odBoxOk 9
      ⟨855, 871, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_41 :
    b5bl_04bb_odBoxOk 9
      ⟨871, 887, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_42 :
    b5bl_04bb_odBoxOk 9
      ⟨887, 903, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_43 :
    b5bl_04bb_odBoxOk 9
      ⟨903, 919, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_44 :
    b5bl_04bb_odBoxOk 9
      ⟨919, 935, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_45 :
    b5bl_04bb_odBoxOk 9
      ⟨935, 967, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_46 :
    b5bl_04bb_odBoxOk 9
      ⟨967, 999, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_47 :
    b5bl_04bb_odBoxOk 9
      ⟨999, 1031, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_48 :
    b5bl_04bb_odBoxOk 9
      ⟨1031, 1063, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_49 :
    b5bl_04bb_odBoxOk 9
      ⟨1063, 1095, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_50 :
    b5bl_04bb_odBoxOk 9
      ⟨1095, 1127, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_51 :
    b5bl_04bb_odBoxOk 9
      ⟨1127, 1159, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_52 :
    b5bl_04bb_odBoxOk 9
      ⟨1159, 1191, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_53 :
    b5bl_04bb_odBoxOk 9
      ⟨1191, 1223, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_54 :
    b5bl_04bb_odBoxOk 9
      ⟨1223, 1255, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_55 :
    b5bl_04bb_odBoxOk 9
      ⟨1255, 1287, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_56 :
    b5bl_04bb_odBoxOk 9
      ⟨1287, 1319, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_57 :
    b5bl_04bb_odBoxOk 9
      ⟨1319, 1351, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_58 :
    b5bl_04bb_odBoxOk 9
      ⟨1351, 1415, 64, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_59 :
    b5bl_04bb_odBoxOk 9
      ⟨1415, 1479, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_60 :
    b5bl_04bb_odBoxOk 9
      ⟨1479, 1543, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_61 :
    b5bl_04bb_odBoxOk 9
      ⟨1543, 1607, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_62 :
    b5bl_04bb_odBoxOk 9
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_63 :
    b5bl_04bb_odBoxOk 9
      ⟨1671, 1735, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_64 :
    b5bl_04bb_odBoxOk 9
      ⟨1735, 1799, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_65 :
    b5bl_04bb_odBoxOk 9
      ⟨1799, 1863, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_66 :
    b5bl_04bb_odBoxOk 9
      ⟨1863, 1927, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_67 :
    b5bl_04bb_odBoxOk 9
      ⟨1927, 1991, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_68 :
    b5bl_04bb_odBoxOk 9
      ⟨1991, 2119, 64, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_69 :
    b5bl_04bb_odBoxOk 9
      ⟨2119, 2247, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_70 :
    b5bl_04bb_odBoxOk 9
      ⟨2247, 2375, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_71 :
    b5bl_04bb_odBoxOk 9
      ⟨2375, 2503, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_72 :
    b5bl_04bb_odBoxOk 9
      ⟨2503, 2631, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_73 :
    b5bl_04bb_odBoxOk 9
      ⟨2631, 2759, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_74 :
    b5bl_04bb_odBoxOk 9
      ⟨2759, 2887, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bb_od9_75 :
    b5bl_04bb_odBoxOk 9
      ⟨2887, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_04bb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bb_pPos b5bl_04bb_pNeg b5bl_04bb_pPosCol b5bl_04bb_pNegCol
      82888 82944 221435 221510 160000 9
      48 1 10 1 b5bl_04bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bb_od9_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
