/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbbaCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.39625,1.396375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t06u_01bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbbba_od9_0 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨80, 81, 8, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_1 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_2 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_3 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_4 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_5 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_6 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨168, 169, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_7 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_8 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_9 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨340, 341, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_10 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨682, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_11 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨683, 684, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_12 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1368, 1369, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_13 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1369, 1370, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_14 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1370, 1371, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_15 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1371, 1372, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_16 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨686, 687, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_17 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨687, 688, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_18 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨344, 345, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_19 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨345, 346, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_20 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_21 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨347, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_22 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_23 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨351, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_24 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_25 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_26 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_27 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_28 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_29 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_30 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨375, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_31 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_32 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨391, 399, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_33 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨399, 407, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_34 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨407, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_35 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨415, 423, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_36 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨423, 431, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_37 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨431, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_38 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨439, 447, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_39 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨447, 463, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_40 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨463, 479, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_41 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨479, 495, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_42 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_43 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨511, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_44 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_45 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_46 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_47 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_48 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_49 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_50 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_51 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_52 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_53 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨671, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_54 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨687, 703, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_55 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨703, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_56 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨719, 751, 32, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_57 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨751, 783, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_58 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨783, 815, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_59 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨815, 847, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_60 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨847, 879, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_61 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨879, 911, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_62 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨911, 943, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_63 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨943, 975, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_64 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨975, 1007, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_65 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1007, 1039, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_66 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1039, 1071, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_67 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1071, 1103, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_68 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1103, 1135, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_69 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1135, 1167, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_70 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1167, 1199, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_71 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1199, 1263, 32, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_72 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1263, 1327, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_73 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1327, 1391, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_74 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1391, 1455, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od9_75 :
    m9t06u_01bbbba_odBoxOk 9
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_01bbbba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 9
      48 1 10 1 m9t06u_01bbbba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od9_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
