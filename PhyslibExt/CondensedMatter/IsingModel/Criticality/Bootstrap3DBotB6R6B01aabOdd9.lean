/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B01aabCore

/-!
# Mixed Odd Chunk 9 for `[0.517744,0.517787]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b6r6b_01aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r6b_01aab_od9_0 :
    b6r6b_01aab_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_1 :
    b6r6b_01aab_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_2 :
    b6r6b_01aab_odBoxOk 9
      ⟨81, 82, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_3 :
    b6r6b_01aab_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_4 :
    b6r6b_01aab_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_5 :
    b6r6b_01aab_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_6 :
    b6r6b_01aab_odBoxOk 9
      ⟨167, 168, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_7 :
    b6r6b_01aab_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_8 :
    b6r6b_01aab_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_9 :
    b6r6b_01aab_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_10 :
    b6r6b_01aab_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_11 :
    b6r6b_01aab_odBoxOk 9
      ⟨679, 681, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_12 :
    b6r6b_01aab_odBoxOk 9
      ⟨681, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_13 :
    b6r6b_01aab_odBoxOk 9
      ⟨683, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_14 :
    b6r6b_01aab_odBoxOk 9
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_15 :
    b6r6b_01aab_odBoxOk 9
      ⟨687, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_16 :
    b6r6b_01aab_odBoxOk 9
      ⟨691, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_17 :
    b6r6b_01aab_odBoxOk 9
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_18 :
    b6r6b_01aab_odBoxOk 9
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_19 :
    b6r6b_01aab_odBoxOk 9
      ⟨703, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_20 :
    b6r6b_01aab_odBoxOk 9
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_21 :
    b6r6b_01aab_odBoxOk 9
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_22 :
    b6r6b_01aab_odBoxOk 9
      ⟨727, 735, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_23 :
    b6r6b_01aab_odBoxOk 9
      ⟨735, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_24 :
    b6r6b_01aab_odBoxOk 9
      ⟨743, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_25 :
    b6r6b_01aab_odBoxOk 9
      ⟨759, 775, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_26 :
    b6r6b_01aab_odBoxOk 9
      ⟨775, 791, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_27 :
    b6r6b_01aab_odBoxOk 9
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_28 :
    b6r6b_01aab_odBoxOk 9
      ⟨807, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_29 :
    b6r6b_01aab_odBoxOk 9
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_30 :
    b6r6b_01aab_odBoxOk 9
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_31 :
    b6r6b_01aab_odBoxOk 9
      ⟨855, 871, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_32 :
    b6r6b_01aab_odBoxOk 9
      ⟨871, 903, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_33 :
    b6r6b_01aab_odBoxOk 9
      ⟨903, 935, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_34 :
    b6r6b_01aab_odBoxOk 9
      ⟨935, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_35 :
    b6r6b_01aab_odBoxOk 9
      ⟨967, 999, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_36 :
    b6r6b_01aab_odBoxOk 9
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_37 :
    b6r6b_01aab_odBoxOk 9
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_38 :
    b6r6b_01aab_odBoxOk 9
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_39 :
    b6r6b_01aab_odBoxOk 9
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_40 :
    b6r6b_01aab_odBoxOk 9
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_41 :
    b6r6b_01aab_odBoxOk 9
      ⟨1159, 1191, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_42 :
    b6r6b_01aab_odBoxOk 9
      ⟨1191, 1223, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_43 :
    b6r6b_01aab_odBoxOk 9
      ⟨1223, 1255, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_44 :
    b6r6b_01aab_odBoxOk 9
      ⟨1255, 1287, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_45 :
    b6r6b_01aab_odBoxOk 9
      ⟨1287, 1351, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_46 :
    b6r6b_01aab_odBoxOk 9
      ⟨1351, 1415, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_47 :
    b6r6b_01aab_odBoxOk 9
      ⟨1415, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_48 :
    b6r6b_01aab_odBoxOk 9
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_49 :
    b6r6b_01aab_odBoxOk 9
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_50 :
    b6r6b_01aab_odBoxOk 9
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_51 :
    b6r6b_01aab_odBoxOk 9
      ⟨1671, 1735, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_52 :
    b6r6b_01aab_odBoxOk 9
      ⟨1735, 1799, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_53 :
    b6r6b_01aab_odBoxOk 9
      ⟨1799, 1863, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_54 :
    b6r6b_01aab_odBoxOk 9
      ⟨1863, 1927, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_55 :
    b6r6b_01aab_odBoxOk 9
      ⟨1927, 1991, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_56 :
    b6r6b_01aab_odBoxOk 9
      ⟨1991, 2055, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_57 :
    b6r6b_01aab_odBoxOk 9
      ⟨2055, 2183, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_58 :
    b6r6b_01aab_odBoxOk 9
      ⟨2183, 2311, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_59 :
    b6r6b_01aab_odBoxOk 9
      ⟨2311, 2439, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_60 :
    b6r6b_01aab_odBoxOk 9
      ⟨2439, 2567, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_61 :
    b6r6b_01aab_odBoxOk 9
      ⟨2567, 2695, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_62 :
    b6r6b_01aab_odBoxOk 9
      ⟨2695, 2823, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_63 :
    b6r6b_01aab_odBoxOk 9
      ⟨5646, 5895, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od9_64 :
    b6r6b_01aab_odBoxOk 9
      ⟨5895, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r6b_01aab_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 9
      48 1 10 1 b6r6b_01aab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r6b_01aab_od10_0 :
    b6r6b_01aab_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_1 :
    b6r6b_01aab_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_2 :
    b6r6b_01aab_odBoxOk 10
      ⟨91, 92, 8, 37, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_3 :
    b6r6b_01aab_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_4 :
    b6r6b_01aab_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_5 :
    b6r6b_01aab_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_6 :
    b6r6b_01aab_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_7 :
    b6r6b_01aab_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_8 :
    b6r6b_01aab_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_9 :
    b6r6b_01aab_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_10 :
    b6r6b_01aab_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_11 :
    b6r6b_01aab_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_12 :
    b6r6b_01aab_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_13 :
    b6r6b_01aab_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_14 :
    b6r6b_01aab_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_15 :
    b6r6b_01aab_odBoxOk 10
      ⟨104, 105, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_16 :
    b6r6b_01aab_odBoxOk 10
      ⟨105, 107, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_17 :
    b6r6b_01aab_odBoxOk 10
      ⟨107, 109, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_18 :
    b6r6b_01aab_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_19 :
    b6r6b_01aab_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_20 :
    b6r6b_01aab_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_21 :
    b6r6b_01aab_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_22 :
    b6r6b_01aab_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_23 :
    b6r6b_01aab_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_24 :
    b6r6b_01aab_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_25 :
    b6r6b_01aab_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_26 :
    b6r6b_01aab_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_27 :
    b6r6b_01aab_odBoxOk 10
      ⟨127, 131, 8, 33, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_28 :
    b6r6b_01aab_odBoxOk 10
      ⟨131, 135, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_29 :
    b6r6b_01aab_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_30 :
    b6r6b_01aab_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_31 :
    b6r6b_01aab_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_32 :
    b6r6b_01aab_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_33 :
    b6r6b_01aab_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_34 :
    b6r6b_01aab_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_35 :
    b6r6b_01aab_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_36 :
    b6r6b_01aab_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_37 :
    b6r6b_01aab_odBoxOk 10
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_38 :
    b6r6b_01aab_odBoxOk 10
      ⟨171, 179, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_39 :
    b6r6b_01aab_odBoxOk 10
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_40 :
    b6r6b_01aab_odBoxOk 10
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_41 :
    b6r6b_01aab_odBoxOk 10
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_42 :
    b6r6b_01aab_odBoxOk 10
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_43 :
    b6r6b_01aab_odBoxOk 10
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_44 :
    b6r6b_01aab_odBoxOk 10
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_45 :
    b6r6b_01aab_odBoxOk 10
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_46 :
    b6r6b_01aab_odBoxOk 10
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_47 :
    b6r6b_01aab_odBoxOk 10
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_48 :
    b6r6b_01aab_odBoxOk 10
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_49 :
    b6r6b_01aab_odBoxOk 10
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_50 :
    b6r6b_01aab_odBoxOk 10
      ⟨267, 283, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_51 :
    b6r6b_01aab_odBoxOk 10
      ⟨283, 299, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_52 :
    b6r6b_01aab_odBoxOk 10
      ⟨299, 315, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_53 :
    b6r6b_01aab_odBoxOk 10
      ⟨315, 331, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_54 :
    b6r6b_01aab_odBoxOk 10
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_55 :
    b6r6b_01aab_odBoxOk 10
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od10_56 :
    b6r6b_01aab_odBoxOk 10
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r6b_01aab_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 10
      48 1 11 1 b6r6b_01aab_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od10_56 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
