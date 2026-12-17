/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B19bCore

/-!
# Mixed Odd Chunk 8 for `[0.5105,0.512]x[1.2475,1.25]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m5b_19b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_19b_od8_0 :
    m5b_19b_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_1 :
    m5b_19b_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_2 :
    m5b_19b_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_3 :
    m5b_19b_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_4 :
    m5b_19b_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_5 :
    m5b_19b_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_6 :
    m5b_19b_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_7 :
    m5b_19b_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_8 :
    m5b_19b_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_9 :
    m5b_19b_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_10 :
    m5b_19b_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_11 :
    m5b_19b_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_12 :
    m5b_19b_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_13 :
    m5b_19b_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_14 :
    m5b_19b_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_15 :
    m5b_19b_odBoxOk 8
      ⟨322, 323, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_16 :
    m5b_19b_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_17 :
    m5b_19b_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_18 :
    m5b_19b_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_19 :
    m5b_19b_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_20 :
    m5b_19b_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_21 :
    m5b_19b_odBoxOk 8
      ⟨651, 653, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_22 :
    m5b_19b_odBoxOk 8
      ⟨653, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_23 :
    m5b_19b_odBoxOk 8
      ⟨655, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_24 :
    m5b_19b_odBoxOk 8
      ⟨657, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_25 :
    m5b_19b_odBoxOk 8
      ⟨659, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_26 :
    m5b_19b_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_27 :
    m5b_19b_odBoxOk 8
      ⟨663, 667, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_28 :
    m5b_19b_odBoxOk 8
      ⟨667, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_29 :
    m5b_19b_odBoxOk 8
      ⟨671, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_30 :
    m5b_19b_odBoxOk 8
      ⟨675, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_31 :
    m5b_19b_odBoxOk 8
      ⟨679, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_32 :
    m5b_19b_odBoxOk 8
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_33 :
    m5b_19b_odBoxOk 8
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_34 :
    m5b_19b_odBoxOk 8
      ⟨691, 699, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_35 :
    m5b_19b_odBoxOk 8
      ⟨699, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_36 :
    m5b_19b_odBoxOk 8
      ⟨707, 715, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_37 :
    m5b_19b_odBoxOk 8
      ⟨715, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_38 :
    m5b_19b_odBoxOk 8
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_39 :
    m5b_19b_odBoxOk 8
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_40 :
    m5b_19b_odBoxOk 8
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_41 :
    m5b_19b_odBoxOk 8
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_42 :
    m5b_19b_odBoxOk 8
      ⟨755, 763, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_43 :
    m5b_19b_odBoxOk 8
      ⟨763, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_44 :
    m5b_19b_odBoxOk 8
      ⟨771, 779, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_45 :
    m5b_19b_odBoxOk 8
      ⟨779, 795, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_46 :
    m5b_19b_odBoxOk 8
      ⟨795, 811, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_47 :
    m5b_19b_odBoxOk 8
      ⟨811, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_48 :
    m5b_19b_odBoxOk 8
      ⟨827, 843, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_49 :
    m5b_19b_odBoxOk 8
      ⟨843, 859, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_50 :
    m5b_19b_odBoxOk 8
      ⟨859, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_51 :
    m5b_19b_odBoxOk 8
      ⟨875, 891, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_52 :
    m5b_19b_odBoxOk 8
      ⟨891, 907, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_53 :
    m5b_19b_odBoxOk 8
      ⟨907, 923, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_54 :
    m5b_19b_odBoxOk 8
      ⟨923, 939, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_55 :
    m5b_19b_odBoxOk 8
      ⟨939, 955, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_56 :
    m5b_19b_odBoxOk 8
      ⟨955, 971, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_57 :
    m5b_19b_odBoxOk 8
      ⟨971, 987, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_58 :
    m5b_19b_odBoxOk 8
      ⟨987, 1019, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_59 :
    m5b_19b_odBoxOk 8
      ⟨1019, 1051, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_60 :
    m5b_19b_odBoxOk 8
      ⟨1051, 1083, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_61 :
    m5b_19b_odBoxOk 8
      ⟨1083, 1115, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_62 :
    m5b_19b_odBoxOk 8
      ⟨1115, 1147, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_63 :
    m5b_19b_odBoxOk 8
      ⟨1147, 1179, 64, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_64 :
    m5b_19b_odBoxOk 8
      ⟨1179, 1211, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_65 :
    m5b_19b_odBoxOk 8
      ⟨1211, 1243, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_66 :
    m5b_19b_odBoxOk 8
      ⟨1243, 1275, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_67 :
    m5b_19b_odBoxOk 8
      ⟨1275, 1339, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_68 :
    m5b_19b_odBoxOk 8
      ⟨1339, 1403, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_69 :
    m5b_19b_odBoxOk 8
      ⟨1403, 1467, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_70 :
    m5b_19b_odBoxOk 8
      ⟨1467, 1531, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_71 :
    m5b_19b_odBoxOk 8
      ⟨1531, 1595, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_72 :
    m5b_19b_odBoxOk 8
      ⟨1595, 1659, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_73 :
    m5b_19b_odBoxOk 8
      ⟨1659, 1723, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_74 :
    m5b_19b_odBoxOk 8
      ⟨1723, 1787, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_75 :
    m5b_19b_odBoxOk 8
      ⟨1787, 1851, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_76 :
    m5b_19b_odBoxOk 8
      ⟨1851, 1979, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_77 :
    m5b_19b_odBoxOk 8
      ⟨1979, 2107, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_78 :
    m5b_19b_odBoxOk 8
      ⟨2107, 2235, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_79 :
    m5b_19b_odBoxOk 8
      ⟨2235, 2363, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_80 :
    m5b_19b_odBoxOk 8
      ⟨2363, 2491, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_81 :
    m5b_19b_odBoxOk 8
      ⟨2491, 2619, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_82 :
    m5b_19b_odBoxOk 8
      ⟨2619, 2747, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_83 :
    m5b_19b_odBoxOk 8
      ⟨2747, 2875, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_84 :
    m5b_19b_odBoxOk 8
      ⟨2875, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19b_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 8
      48 1
      1051 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 8
      48 1
      9 1 (m5b_19b_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_59 <|
  hr
private theorem m5b_19b_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 8
      48 1
      1051 64 m5b_19b_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19b_od8_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_19b_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19b_pPos m5b_19b_pNeg m5b_19b_pPosCol m5b_19b_pNegCol
      1021 1024 2495 2500 2000 8
      48 1
      9 1 m5b_19b_od8_boxes = true :=
  m5b_19b_od8_ok_s0 <|
  m5b_19b_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
