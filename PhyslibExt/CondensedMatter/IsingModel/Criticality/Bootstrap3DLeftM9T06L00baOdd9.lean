/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06L00baCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.516875]x[1.39425,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t06l_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06l_00ba_od9_0 :
    m9t06l_00ba_odBoxOk 9
      ⟨80, 81, 8, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_1 :
    m9t06l_00ba_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_2 :
    m9t06l_00ba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_3 :
    m9t06l_00ba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_4 :
    m9t06l_00ba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_5 :
    m9t06l_00ba_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_6 :
    m9t06l_00ba_odBoxOk 9
      ⟨168, 169, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_7 :
    m9t06l_00ba_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_8 :
    m9t06l_00ba_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_9 :
    m9t06l_00ba_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_10 :
    m9t06l_00ba_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_11 :
    m9t06l_00ba_odBoxOk 9
      ⟨683, 684, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_12 :
    m9t06l_00ba_odBoxOk 9
      ⟨684, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_13 :
    m9t06l_00ba_odBoxOk 9
      ⟨685, 686, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_14 :
    m9t06l_00ba_odBoxOk 9
      ⟨686, 687, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_15 :
    m9t06l_00ba_odBoxOk 9
      ⟨687, 689, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_16 :
    m9t06l_00ba_odBoxOk 9
      ⟨689, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_17 :
    m9t06l_00ba_odBoxOk 9
      ⟨691, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_18 :
    m9t06l_00ba_odBoxOk 9
      ⟨693, 697, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_19 :
    m9t06l_00ba_odBoxOk 9
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_20 :
    m9t06l_00ba_odBoxOk 9
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_21 :
    m9t06l_00ba_odBoxOk 9
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_22 :
    m9t06l_00ba_odBoxOk 9
      ⟨709, 717, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_23 :
    m9t06l_00ba_odBoxOk 9
      ⟨717, 725, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_24 :
    m9t06l_00ba_odBoxOk 9
      ⟨725, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_25 :
    m9t06l_00ba_odBoxOk 9
      ⟨733, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_26 :
    m9t06l_00ba_odBoxOk 9
      ⟨741, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_27 :
    m9t06l_00ba_odBoxOk 9
      ⟨749, 765, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_28 :
    m9t06l_00ba_odBoxOk 9
      ⟨765, 781, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_29 :
    m9t06l_00ba_odBoxOk 9
      ⟨781, 797, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_30 :
    m9t06l_00ba_odBoxOk 9
      ⟨797, 813, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_31 :
    m9t06l_00ba_odBoxOk 9
      ⟨813, 829, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_32 :
    m9t06l_00ba_odBoxOk 9
      ⟨829, 845, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_33 :
    m9t06l_00ba_odBoxOk 9
      ⟨845, 861, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_34 :
    m9t06l_00ba_odBoxOk 9
      ⟨861, 877, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_35 :
    m9t06l_00ba_odBoxOk 9
      ⟨877, 893, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_36 :
    m9t06l_00ba_odBoxOk 9
      ⟨893, 925, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_37 :
    m9t06l_00ba_odBoxOk 9
      ⟨925, 957, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_38 :
    m9t06l_00ba_odBoxOk 9
      ⟨957, 989, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_39 :
    m9t06l_00ba_odBoxOk 9
      ⟨989, 1021, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_40 :
    m9t06l_00ba_odBoxOk 9
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_41 :
    m9t06l_00ba_odBoxOk 9
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_42 :
    m9t06l_00ba_odBoxOk 9
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_43 :
    m9t06l_00ba_odBoxOk 9
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_44 :
    m9t06l_00ba_odBoxOk 9
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_45 :
    m9t06l_00ba_odBoxOk 9
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_46 :
    m9t06l_00ba_odBoxOk 9
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_47 :
    m9t06l_00ba_odBoxOk 9
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_48 :
    m9t06l_00ba_odBoxOk 9
      ⟨1277, 1309, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_49 :
    m9t06l_00ba_odBoxOk 9
      ⟨1309, 1341, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_50 :
    m9t06l_00ba_odBoxOk 9
      ⟨1341, 1373, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_51 :
    m9t06l_00ba_odBoxOk 9
      ⟨1373, 1405, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_52 :
    m9t06l_00ba_odBoxOk 9
      ⟨1405, 1437, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_53 :
    m9t06l_00ba_odBoxOk 9
      ⟨1437, 1501, 64, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_54 :
    m9t06l_00ba_odBoxOk 9
      ⟨1501, 1565, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_55 :
    m9t06l_00ba_odBoxOk 9
      ⟨1565, 1629, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_56 :
    m9t06l_00ba_odBoxOk 9
      ⟨1629, 1693, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_57 :
    m9t06l_00ba_odBoxOk 9
      ⟨1693, 1757, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_58 :
    m9t06l_00ba_odBoxOk 9
      ⟨1757, 1821, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_59 :
    m9t06l_00ba_odBoxOk 9
      ⟨1821, 1885, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_60 :
    m9t06l_00ba_odBoxOk 9
      ⟨1885, 1949, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_61 :
    m9t06l_00ba_odBoxOk 9
      ⟨1949, 2013, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_62 :
    m9t06l_00ba_odBoxOk 9
      ⟨2013, 2077, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_63 :
    m9t06l_00ba_odBoxOk 9
      ⟨2077, 2141, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_64 :
    m9t06l_00ba_odBoxOk 9
      ⟨2141, 2205, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_65 :
    m9t06l_00ba_odBoxOk 9
      ⟨2205, 2269, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_66 :
    m9t06l_00ba_odBoxOk 9
      ⟨2269, 2333, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_67 :
    m9t06l_00ba_odBoxOk 9
      ⟨2333, 2397, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_68 :
    m9t06l_00ba_odBoxOk 9
      ⟨2397, 2525, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_69 :
    m9t06l_00ba_odBoxOk 9
      ⟨2525, 2653, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_70 :
    m9t06l_00ba_odBoxOk 9
      ⟨2653, 2781, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_71 :
    m9t06l_00ba_odBoxOk 9
      ⟨2781, 2909, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00ba_od9_72 :
    m9t06l_00ba_odBoxOk 9
      ⟨2909, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t06l_00ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00ba_pPos m9t06l_00ba_pNeg m9t06l_00ba_pPosCol m9t06l_00ba_pNegCol
      4134 4135 11154 11156 8000 9
      48 1 10 1 m9t06l_00ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00ba_od9_72 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
