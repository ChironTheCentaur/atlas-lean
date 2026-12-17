/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 9 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od9_0 :
    b6sh_07bbbba_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_1 :
    b6sh_07bbbba_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_2 :
    b6sh_07bbbba_odBoxOk 9
      ⟨81, 82, 8, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_3 :
    b6sh_07bbbba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_4 :
    b6sh_07bbbba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_5 :
    b6sh_07bbbba_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_6 :
    b6sh_07bbbba_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_7 :
    b6sh_07bbbba_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_8 :
    b6sh_07bbbba_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_9 :
    b6sh_07bbbba_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_10 :
    b6sh_07bbbba_odBoxOk 9
      ⟨339, 340, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_11 :
    b6sh_07bbbba_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_12 :
    b6sh_07bbbba_odBoxOk 9
      ⟨681, 682, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_13 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1364, 1365, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_14 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1365, 1366, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_15 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1366, 1367, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_16 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1367, 1368, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_17 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1368, 1369, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_18 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1369, 1370, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_19 :
    b6sh_07bbbba_odBoxOk 9
      ⟨685, 686, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_20 :
    b6sh_07bbbba_odBoxOk 9
      ⟨686, 687, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_21 :
    b6sh_07bbbba_odBoxOk 9
      ⟨687, 689, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_22 :
    b6sh_07bbbba_odBoxOk 9
      ⟨689, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_23 :
    b6sh_07bbbba_odBoxOk 9
      ⟨691, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_24 :
    b6sh_07bbbba_odBoxOk 9
      ⟨693, 697, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_25 :
    b6sh_07bbbba_odBoxOk 9
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_26 :
    b6sh_07bbbba_odBoxOk 9
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_27 :
    b6sh_07bbbba_odBoxOk 9
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_28 :
    b6sh_07bbbba_odBoxOk 9
      ⟨709, 717, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_29 :
    b6sh_07bbbba_odBoxOk 9
      ⟨717, 725, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_30 :
    b6sh_07bbbba_odBoxOk 9
      ⟨725, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_31 :
    b6sh_07bbbba_odBoxOk 9
      ⟨733, 741, 64, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_32 :
    b6sh_07bbbba_odBoxOk 9
      ⟨741, 749, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_33 :
    b6sh_07bbbba_odBoxOk 9
      ⟨749, 765, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_34 :
    b6sh_07bbbba_odBoxOk 9
      ⟨765, 781, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_35 :
    b6sh_07bbbba_odBoxOk 9
      ⟨781, 797, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_36 :
    b6sh_07bbbba_odBoxOk 9
      ⟨797, 813, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_37 :
    b6sh_07bbbba_odBoxOk 9
      ⟨813, 829, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_38 :
    b6sh_07bbbba_odBoxOk 9
      ⟨829, 845, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_39 :
    b6sh_07bbbba_odBoxOk 9
      ⟨845, 861, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_40 :
    b6sh_07bbbba_odBoxOk 9
      ⟨861, 877, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_41 :
    b6sh_07bbbba_odBoxOk 9
      ⟨877, 893, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_42 :
    b6sh_07bbbba_odBoxOk 9
      ⟨893, 925, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_43 :
    b6sh_07bbbba_odBoxOk 9
      ⟨925, 957, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_44 :
    b6sh_07bbbba_odBoxOk 9
      ⟨957, 989, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_45 :
    b6sh_07bbbba_odBoxOk 9
      ⟨989, 1021, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_46 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_47 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_48 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_49 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_50 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_51 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_52 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_53 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_54 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1277, 1309, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_55 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1309, 1341, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_56 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1341, 1405, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_57 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1405, 1469, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_58 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1469, 1533, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_59 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1533, 1597, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_60 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1597, 1661, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_61 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1661, 1725, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_62 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1725, 1789, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_63 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1789, 1853, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_64 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1853, 1917, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_65 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1917, 1981, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_66 :
    b6sh_07bbbba_odBoxOk 9
      ⟨1981, 2045, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_67 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2045, 2109, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_68 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2109, 2173, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_69 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2173, 2237, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_70 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2237, 2301, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_71 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2301, 2429, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_72 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2429, 2557, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_73 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2557, 2685, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_74 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2685, 2813, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_75 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2813, 2941, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od9_76 :
    b6sh_07bbbba_odBoxOk 9
      ⟨2941, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6sh_07bbbba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 9
      48 1 10 1 b6sh_07bbbba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od9_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
