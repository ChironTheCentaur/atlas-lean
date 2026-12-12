/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.51675]x[1.399,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t08_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06ba_od9_0 :
    m9t08_06ba_odBoxOk 9
      ⟨160, 161, 16, 50, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_1 :
    m9t08_06ba_odBoxOk 9
      ⟨161, 163, 16, 50, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_2 :
    m9t08_06ba_odBoxOk 9
      ⟨163, 165, 16, 50, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_3 :
    m9t08_06ba_odBoxOk 9
      ⟨165, 166, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_4 :
    m9t08_06ba_odBoxOk 9
      ⟨166, 167, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_5 :
    m9t08_06ba_odBoxOk 9
      ⟨167, 168, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_6 :
    m9t08_06ba_odBoxOk 9
      ⟨168, 169, 16, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_7 :
    m9t08_06ba_odBoxOk 9
      ⟨338, 339, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_8 :
    m9t08_06ba_odBoxOk 9
      ⟨339, 340, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_9 :
    m9t08_06ba_odBoxOk 9
      ⟨340, 341, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_10 :
    m9t08_06ba_odBoxOk 9
      ⟨341, 342, 32, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_11 :
    m9t08_06ba_odBoxOk 9
      ⟨684, 685, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_12 :
    m9t08_06ba_odBoxOk 9
      ⟨685, 686, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_13 :
    m9t08_06ba_odBoxOk 9
      ⟨686, 687, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_14 :
    m9t08_06ba_odBoxOk 9
      ⟨687, 688, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_15 :
    m9t08_06ba_odBoxOk 9
      ⟨688, 689, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_16 :
    m9t08_06ba_odBoxOk 9
      ⟨689, 691, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_17 :
    m9t08_06ba_odBoxOk 9
      ⟨691, 693, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_18 :
    m9t08_06ba_odBoxOk 9
      ⟨693, 695, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_19 :
    m9t08_06ba_odBoxOk 9
      ⟨695, 699, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_20 :
    m9t08_06ba_odBoxOk 9
      ⟨699, 703, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_21 :
    m9t08_06ba_odBoxOk 9
      ⟨703, 707, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_22 :
    m9t08_06ba_odBoxOk 9
      ⟨707, 715, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_23 :
    m9t08_06ba_odBoxOk 9
      ⟨715, 723, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_24 :
    m9t08_06ba_odBoxOk 9
      ⟨723, 731, 64, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_25 :
    m9t08_06ba_odBoxOk 9
      ⟨731, 739, 64, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_26 :
    m9t08_06ba_odBoxOk 9
      ⟨739, 747, 64, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_27 :
    m9t08_06ba_odBoxOk 9
      ⟨747, 763, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_28 :
    m9t08_06ba_odBoxOk 9
      ⟨763, 779, 64, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_29 :
    m9t08_06ba_odBoxOk 9
      ⟨779, 795, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_30 :
    m9t08_06ba_odBoxOk 9
      ⟨795, 811, 64, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_31 :
    m9t08_06ba_odBoxOk 9
      ⟨811, 827, 64, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_32 :
    m9t08_06ba_odBoxOk 9
      ⟨827, 843, 64, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_33 :
    m9t08_06ba_odBoxOk 9
      ⟨843, 859, 64, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_34 :
    m9t08_06ba_odBoxOk 9
      ⟨859, 875, 64, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_35 :
    m9t08_06ba_odBoxOk 9
      ⟨875, 891, 64, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_36 :
    m9t08_06ba_odBoxOk 9
      ⟨891, 907, 64, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_37 :
    m9t08_06ba_odBoxOk 9
      ⟨907, 939, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_38 :
    m9t08_06ba_odBoxOk 9
      ⟨939, 971, 64, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_39 :
    m9t08_06ba_odBoxOk 9
      ⟨971, 1003, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_40 :
    m9t08_06ba_odBoxOk 9
      ⟨1003, 1035, 64, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_41 :
    m9t08_06ba_odBoxOk 9
      ⟨1035, 1067, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_42 :
    m9t08_06ba_odBoxOk 9
      ⟨1067, 1099, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_43 :
    m9t08_06ba_odBoxOk 9
      ⟨1099, 1131, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_44 :
    m9t08_06ba_odBoxOk 9
      ⟨1131, 1163, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_45 :
    m9t08_06ba_odBoxOk 9
      ⟨1163, 1195, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_46 :
    m9t08_06ba_odBoxOk 9
      ⟨1195, 1227, 64, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_47 :
    m9t08_06ba_odBoxOk 9
      ⟨1227, 1259, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_48 :
    m9t08_06ba_odBoxOk 9
      ⟨1259, 1291, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_49 :
    m9t08_06ba_odBoxOk 9
      ⟨1291, 1323, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_50 :
    m9t08_06ba_odBoxOk 9
      ⟨1323, 1355, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_51 :
    m9t08_06ba_odBoxOk 9
      ⟨1355, 1387, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_52 :
    m9t08_06ba_odBoxOk 9
      ⟨1387, 1419, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_53 :
    m9t08_06ba_odBoxOk 9
      ⟨1419, 1451, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_54 :
    m9t08_06ba_odBoxOk 9
      ⟨1451, 1483, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_55 :
    m9t08_06ba_odBoxOk 9
      ⟨1483, 1515, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_56 :
    m9t08_06ba_odBoxOk 9
      ⟨1515, 1579, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_57 :
    m9t08_06ba_odBoxOk 9
      ⟨1579, 1643, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_58 :
    m9t08_06ba_odBoxOk 9
      ⟨1643, 1707, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_59 :
    m9t08_06ba_odBoxOk 9
      ⟨1707, 1771, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_60 :
    m9t08_06ba_odBoxOk 9
      ⟨1771, 1835, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_61 :
    m9t08_06ba_odBoxOk 9
      ⟨1835, 1899, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_62 :
    m9t08_06ba_odBoxOk 9
      ⟨1899, 1963, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_63 :
    m9t08_06ba_odBoxOk 9
      ⟨1963, 2027, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_64 :
    m9t08_06ba_odBoxOk 9
      ⟨2027, 2091, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_65 :
    m9t08_06ba_odBoxOk 9
      ⟨2091, 2155, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_66 :
    m9t08_06ba_odBoxOk 9
      ⟨2155, 2219, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_67 :
    m9t08_06ba_odBoxOk 9
      ⟨2219, 2283, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_68 :
    m9t08_06ba_odBoxOk 9
      ⟨2283, 2347, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_69 :
    m9t08_06ba_odBoxOk 9
      ⟨2347, 2411, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_70 :
    m9t08_06ba_odBoxOk 9
      ⟨2411, 2475, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_71 :
    m9t08_06ba_odBoxOk 9
      ⟨2475, 2603, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_72 :
    m9t08_06ba_odBoxOk 9
      ⟨2603, 2731, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_73 :
    m9t08_06ba_odBoxOk 9
      ⟨2731, 2859, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_74 :
    m9t08_06ba_odBoxOk 9
      ⟨2859, 2987, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_75 :
    m9t08_06ba_odBoxOk 9
      ⟨2987, 3115, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_76 :
    m9t08_06ba_odBoxOk 9
      ⟨3115, 3243, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_77 :
    m9t08_06ba_odBoxOk 9
      ⟨3243, 3371, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_78 :
    m9t08_06ba_odBoxOk 9
      ⟨3371, 3499, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_79 :
    m9t08_06ba_odBoxOk 9
      ⟨3499, 3627, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_80 :
    m9t08_06ba_odBoxOk 9
      ⟨3627, 3840, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 9
      60 1
      1771 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 9
      60 1
      10 1 (m9t08_06ba_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_59 <|
  hr
private theorem m9t08_06ba_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 9
      60 1
      1771 64 m9t08_06ba_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od9_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_06ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 9
      60 1
      10 1 m9t08_06ba_od9_boxes = true :=
  m9t08_06ba_od9_ok_s0 <|
  m9t08_06ba_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
