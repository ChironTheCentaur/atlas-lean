/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01aaCore

/-!
# Mixed Odd Chunk 9 for `[0.5177,0.517875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `b6r2b_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_01aa_od9_0 :
    b6r2b_01aa_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_1 :
    b6r2b_01aa_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_2 :
    b6r2b_01aa_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_3 :
    b6r2b_01aa_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_4 :
    b6r2b_01aa_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_5 :
    b6r2b_01aa_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_6 :
    b6r2b_01aa_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_7 :
    b6r2b_01aa_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_8 :
    b6r2b_01aa_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_9 :
    b6r2b_01aa_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_10 :
    b6r2b_01aa_odBoxOk 9
      ⟨337, 338, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_11 :
    b6r2b_01aa_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_12 :
    b6r2b_01aa_odBoxOk 9
      ⟨677, 679, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_13 :
    b6r2b_01aa_odBoxOk 9
      ⟨679, 681, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_14 :
    b6r2b_01aa_odBoxOk 9
      ⟨681, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_15 :
    b6r2b_01aa_odBoxOk 9
      ⟨683, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_16 :
    b6r2b_01aa_odBoxOk 9
      ⟨685, 689, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_17 :
    b6r2b_01aa_odBoxOk 9
      ⟨689, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_18 :
    b6r2b_01aa_odBoxOk 9
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_19 :
    b6r2b_01aa_odBoxOk 9
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_20 :
    b6r2b_01aa_odBoxOk 9
      ⟨701, 709, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_21 :
    b6r2b_01aa_odBoxOk 9
      ⟨709, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_22 :
    b6r2b_01aa_odBoxOk 9
      ⟨717, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_23 :
    b6r2b_01aa_odBoxOk 9
      ⟨725, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_24 :
    b6r2b_01aa_odBoxOk 9
      ⟨733, 741, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_25 :
    b6r2b_01aa_odBoxOk 9
      ⟨741, 757, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_26 :
    b6r2b_01aa_odBoxOk 9
      ⟨757, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_27 :
    b6r2b_01aa_odBoxOk 9
      ⟨773, 789, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_28 :
    b6r2b_01aa_odBoxOk 9
      ⟨789, 805, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_29 :
    b6r2b_01aa_odBoxOk 9
      ⟨805, 821, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_30 :
    b6r2b_01aa_odBoxOk 9
      ⟨821, 837, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_31 :
    b6r2b_01aa_odBoxOk 9
      ⟨837, 853, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_32 :
    b6r2b_01aa_odBoxOk 9
      ⟨853, 869, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_33 :
    b6r2b_01aa_odBoxOk 9
      ⟨869, 901, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_34 :
    b6r2b_01aa_odBoxOk 9
      ⟨901, 933, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_35 :
    b6r2b_01aa_odBoxOk 9
      ⟨933, 965, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_36 :
    b6r2b_01aa_odBoxOk 9
      ⟨965, 997, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_37 :
    b6r2b_01aa_odBoxOk 9
      ⟨997, 1029, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_38 :
    b6r2b_01aa_odBoxOk 9
      ⟨1029, 1061, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_39 :
    b6r2b_01aa_odBoxOk 9
      ⟨1061, 1093, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_40 :
    b6r2b_01aa_odBoxOk 9
      ⟨1093, 1125, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_41 :
    b6r2b_01aa_odBoxOk 9
      ⟨1125, 1157, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_42 :
    b6r2b_01aa_odBoxOk 9
      ⟨1157, 1189, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_43 :
    b6r2b_01aa_odBoxOk 9
      ⟨1189, 1221, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_44 :
    b6r2b_01aa_odBoxOk 9
      ⟨1221, 1253, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_45 :
    b6r2b_01aa_odBoxOk 9
      ⟨1253, 1285, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_46 :
    b6r2b_01aa_odBoxOk 9
      ⟨1285, 1317, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_47 :
    b6r2b_01aa_odBoxOk 9
      ⟨1317, 1381, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_48 :
    b6r2b_01aa_odBoxOk 9
      ⟨1381, 1445, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_49 :
    b6r2b_01aa_odBoxOk 9
      ⟨1445, 1509, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_50 :
    b6r2b_01aa_odBoxOk 9
      ⟨1509, 1573, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_51 :
    b6r2b_01aa_odBoxOk 9
      ⟨1573, 1637, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_52 :
    b6r2b_01aa_odBoxOk 9
      ⟨1637, 1701, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_53 :
    b6r2b_01aa_odBoxOk 9
      ⟨1701, 1765, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_54 :
    b6r2b_01aa_odBoxOk 9
      ⟨1765, 1829, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_55 :
    b6r2b_01aa_odBoxOk 9
      ⟨1829, 1893, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_56 :
    b6r2b_01aa_odBoxOk 9
      ⟨1893, 1957, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_57 :
    b6r2b_01aa_odBoxOk 9
      ⟨1957, 2021, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_58 :
    b6r2b_01aa_odBoxOk 9
      ⟨2021, 2085, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_59 :
    b6r2b_01aa_odBoxOk 9
      ⟨2085, 2213, 64, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_60 :
    b6r2b_01aa_odBoxOk 9
      ⟨2213, 2341, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_61 :
    b6r2b_01aa_odBoxOk 9
      ⟨2341, 2469, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_62 :
    b6r2b_01aa_odBoxOk 9
      ⟨2469, 2597, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_63 :
    b6r2b_01aa_odBoxOk 9
      ⟨2597, 2725, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_64 :
    b6r2b_01aa_odBoxOk 9
      ⟨2725, 2853, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_65 :
    b6r2b_01aa_odBoxOk 9
      ⟨5706, 5925, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od9_66 :
    b6r2b_01aa_odBoxOk 9
      ⟨5925, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r2b_01aa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01aa_pPos b6r2b_01aa_pNeg b6r2b_01aa_pPosCol b6r2b_01aa_pNegCol
      20708 20715 55920 55930 40000 9
      48 1 10 1 b6r2b_01aa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od9_66 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2b_01aa_od10_0 :
    b6r2b_01aa_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_1 :
    b6r2b_01aa_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_2 :
    b6r2b_01aa_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_3 :
    b6r2b_01aa_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_4 :
    b6r2b_01aa_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_5 :
    b6r2b_01aa_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_6 :
    b6r2b_01aa_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_7 :
    b6r2b_01aa_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_8 :
    b6r2b_01aa_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_9 :
    b6r2b_01aa_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_10 :
    b6r2b_01aa_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_11 :
    b6r2b_01aa_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_12 :
    b6r2b_01aa_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_13 :
    b6r2b_01aa_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_14 :
    b6r2b_01aa_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_15 :
    b6r2b_01aa_odBoxOk 10
      ⟨52, 53, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_16 :
    b6r2b_01aa_odBoxOk 10
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_17 :
    b6r2b_01aa_odBoxOk 10
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_18 :
    b6r2b_01aa_odBoxOk 10
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_19 :
    b6r2b_01aa_odBoxOk 10
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_20 :
    b6r2b_01aa_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_21 :
    b6r2b_01aa_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_22 :
    b6r2b_01aa_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_23 :
    b6r2b_01aa_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_24 :
    b6r2b_01aa_odBoxOk 10
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_25 :
    b6r2b_01aa_odBoxOk 10
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_26 :
    b6r2b_01aa_odBoxOk 10
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_27 :
    b6r2b_01aa_odBoxOk 10
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_28 :
    b6r2b_01aa_odBoxOk 10
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_29 :
    b6r2b_01aa_odBoxOk 10
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_30 :
    b6r2b_01aa_odBoxOk 10
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_31 :
    b6r2b_01aa_odBoxOk 10
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_32 :
    b6r2b_01aa_odBoxOk 10
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_33 :
    b6r2b_01aa_odBoxOk 10
      ⟨79, 83, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_34 :
    b6r2b_01aa_odBoxOk 10
      ⟨83, 87, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_35 :
    b6r2b_01aa_odBoxOk 10
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_36 :
    b6r2b_01aa_odBoxOk 10
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_37 :
    b6r2b_01aa_odBoxOk 10
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_38 :
    b6r2b_01aa_odBoxOk 10
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_39 :
    b6r2b_01aa_odBoxOk 10
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_40 :
    b6r2b_01aa_odBoxOk 10
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_41 :
    b6r2b_01aa_odBoxOk 10
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_42 :
    b6r2b_01aa_odBoxOk 10
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_43 :
    b6r2b_01aa_odBoxOk 10
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_44 :
    b6r2b_01aa_odBoxOk 10
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_45 :
    b6r2b_01aa_odBoxOk 10
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_46 :
    b6r2b_01aa_odBoxOk 10
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_47 :
    b6r2b_01aa_odBoxOk 10
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_48 :
    b6r2b_01aa_odBoxOk 10
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_49 :
    b6r2b_01aa_odBoxOk 10
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_50 :
    b6r2b_01aa_odBoxOk 10
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01aa_od10_51 :
    b6r2b_01aa_odBoxOk 10
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r2b_01aa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01aa_pPos b6r2b_01aa_pNeg b6r2b_01aa_pPosCol b6r2b_01aa_pNegCol
      20708 20715 55920 55930 40000 10
      48 1 11 1 b6r2b_01aa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01aa_od10_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
