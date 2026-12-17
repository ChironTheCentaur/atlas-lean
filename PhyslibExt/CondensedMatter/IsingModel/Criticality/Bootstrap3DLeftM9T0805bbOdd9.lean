/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805bbCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.3985,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t08_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05bb_od9_0 :
    m9t08_05bb_odBoxOk 9
      ⟨160, 161, 16, 50, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_1 :
    m9t08_05bb_odBoxOk 9
      ⟨161, 163, 16, 50, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_2 :
    m9t08_05bb_odBoxOk 9
      ⟨163, 165, 16, 50, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_3 :
    m9t08_05bb_odBoxOk 9
      ⟨165, 166, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_4 :
    m9t08_05bb_odBoxOk 9
      ⟨166, 167, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_5 :
    m9t08_05bb_odBoxOk 9
      ⟨167, 168, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_6 :
    m9t08_05bb_odBoxOk 9
      ⟨168, 169, 16, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_7 :
    m9t08_05bb_odBoxOk 9
      ⟨338, 339, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_8 :
    m9t08_05bb_odBoxOk 9
      ⟨339, 340, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_9 :
    m9t08_05bb_odBoxOk 9
      ⟨340, 341, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_10 :
    m9t08_05bb_odBoxOk 9
      ⟨341, 342, 32, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_11 :
    m9t08_05bb_odBoxOk 9
      ⟨684, 685, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_12 :
    m9t08_05bb_odBoxOk 9
      ⟨685, 686, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_13 :
    m9t08_05bb_odBoxOk 9
      ⟨686, 687, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_14 :
    m9t08_05bb_odBoxOk 9
      ⟨687, 688, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_15 :
    m9t08_05bb_odBoxOk 9
      ⟨688, 689, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_16 :
    m9t08_05bb_odBoxOk 9
      ⟨689, 691, 64, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_17 :
    m9t08_05bb_odBoxOk 9
      ⟨691, 693, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_18 :
    m9t08_05bb_odBoxOk 9
      ⟨693, 695, 64, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_19 :
    m9t08_05bb_odBoxOk 9
      ⟨695, 699, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_20 :
    m9t08_05bb_odBoxOk 9
      ⟨699, 703, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_21 :
    m9t08_05bb_odBoxOk 9
      ⟨703, 707, 64, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_22 :
    m9t08_05bb_odBoxOk 9
      ⟨707, 715, 64, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_23 :
    m9t08_05bb_odBoxOk 9
      ⟨715, 723, 64, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_24 :
    m9t08_05bb_odBoxOk 9
      ⟨723, 731, 64, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_25 :
    m9t08_05bb_odBoxOk 9
      ⟨731, 739, 64, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_26 :
    m9t08_05bb_odBoxOk 9
      ⟨739, 747, 64, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_27 :
    m9t08_05bb_odBoxOk 9
      ⟨747, 763, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_28 :
    m9t08_05bb_odBoxOk 9
      ⟨763, 779, 64, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_29 :
    m9t08_05bb_odBoxOk 9
      ⟨779, 795, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_30 :
    m9t08_05bb_odBoxOk 9
      ⟨795, 811, 64, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_31 :
    m9t08_05bb_odBoxOk 9
      ⟨811, 827, 64, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_32 :
    m9t08_05bb_odBoxOk 9
      ⟨827, 843, 64, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_33 :
    m9t08_05bb_odBoxOk 9
      ⟨843, 859, 64, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_34 :
    m9t08_05bb_odBoxOk 9
      ⟨859, 875, 64, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_35 :
    m9t08_05bb_odBoxOk 9
      ⟨875, 891, 64, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_36 :
    m9t08_05bb_odBoxOk 9
      ⟨891, 923, 64, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_37 :
    m9t08_05bb_odBoxOk 9
      ⟨923, 955, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_38 :
    m9t08_05bb_odBoxOk 9
      ⟨955, 987, 64, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_39 :
    m9t08_05bb_odBoxOk 9
      ⟨987, 1019, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_40 :
    m9t08_05bb_odBoxOk 9
      ⟨1019, 1051, 64, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_41 :
    m9t08_05bb_odBoxOk 9
      ⟨1051, 1083, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_42 :
    m9t08_05bb_odBoxOk 9
      ⟨1083, 1115, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_43 :
    m9t08_05bb_odBoxOk 9
      ⟨1115, 1147, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_44 :
    m9t08_05bb_odBoxOk 9
      ⟨1147, 1179, 64, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_45 :
    m9t08_05bb_odBoxOk 9
      ⟨1179, 1211, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_46 :
    m9t08_05bb_odBoxOk 9
      ⟨1211, 1243, 64, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_47 :
    m9t08_05bb_odBoxOk 9
      ⟨1243, 1275, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_48 :
    m9t08_05bb_odBoxOk 9
      ⟨1275, 1307, 64, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_49 :
    m9t08_05bb_odBoxOk 9
      ⟨1307, 1339, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_50 :
    m9t08_05bb_odBoxOk 9
      ⟨1339, 1371, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_51 :
    m9t08_05bb_odBoxOk 9
      ⟨1371, 1403, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_52 :
    m9t08_05bb_odBoxOk 9
      ⟨1403, 1435, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_53 :
    m9t08_05bb_odBoxOk 9
      ⟨1435, 1467, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_54 :
    m9t08_05bb_odBoxOk 9
      ⟨1467, 1499, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_55 :
    m9t08_05bb_odBoxOk 9
      ⟨1499, 1563, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_56 :
    m9t08_05bb_odBoxOk 9
      ⟨1563, 1627, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_57 :
    m9t08_05bb_odBoxOk 9
      ⟨1627, 1691, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_58 :
    m9t08_05bb_odBoxOk 9
      ⟨1691, 1755, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_59 :
    m9t08_05bb_odBoxOk 9
      ⟨1755, 1819, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_60 :
    m9t08_05bb_odBoxOk 9
      ⟨1819, 1883, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_61 :
    m9t08_05bb_odBoxOk 9
      ⟨1883, 1947, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_62 :
    m9t08_05bb_odBoxOk 9
      ⟨1947, 2011, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_63 :
    m9t08_05bb_odBoxOk 9
      ⟨2011, 2075, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_64 :
    m9t08_05bb_odBoxOk 9
      ⟨2075, 2139, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_65 :
    m9t08_05bb_odBoxOk 9
      ⟨2139, 2203, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_66 :
    m9t08_05bb_odBoxOk 9
      ⟨2203, 2267, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_67 :
    m9t08_05bb_odBoxOk 9
      ⟨2267, 2331, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_68 :
    m9t08_05bb_odBoxOk 9
      ⟨2331, 2395, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_69 :
    m9t08_05bb_odBoxOk 9
      ⟨2395, 2459, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_70 :
    m9t08_05bb_odBoxOk 9
      ⟨2459, 2587, 64, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_71 :
    m9t08_05bb_odBoxOk 9
      ⟨2587, 2715, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_72 :
    m9t08_05bb_odBoxOk 9
      ⟨2715, 2843, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_73 :
    m9t08_05bb_odBoxOk 9
      ⟨2843, 2971, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_74 :
    m9t08_05bb_odBoxOk 9
      ⟨2971, 3099, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_75 :
    m9t08_05bb_odBoxOk 9
      ⟨3099, 3227, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_76 :
    m9t08_05bb_odBoxOk 9
      ⟨3227, 3355, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_77 :
    m9t08_05bb_odBoxOk 9
      ⟨3355, 3483, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_78 :
    m9t08_05bb_odBoxOk 9
      ⟨3483, 3611, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_79 :
    m9t08_05bb_odBoxOk 9
      ⟨7222, 7451, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_80 :
    m9t08_05bb_odBoxOk 9
      ⟨7451, 7680, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05bb_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 9
      60 1
      1819 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 9
      60 1
      10 1 (m9t08_05bb_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_59 <|
  hr
private theorem m9t08_05bb_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 9
      60 1
      1819 64 m9t08_05bb_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05bb_od9_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_05bb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05bb_pPos m9t08_05bb_pNeg m9t08_05bb_pPosCol m9t08_05bb_pNegCol
      2067 2068 5594 5596 4000 9
      60 1
      10 1 m9t08_05bb_od9_boxes = true :=
  m9t08_05bb_od9_ok_s0 <|
  m9t08_05bb_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
