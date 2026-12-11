/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbCore

/-!
# Mixed Odd Chunk 9 for `[0.518225,0.5184]x[1.39625,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6q1_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bbb_od9_0 :
    b6q1_03bbb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_1 :
    b6q1_03bbb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_2 :
    b6q1_03bbb_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_3 :
    b6q1_03bbb_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_4 :
    b6q1_03bbb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_5 :
    b6q1_03bbb_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_6 :
    b6q1_03bbb_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_7 :
    b6q1_03bbb_odBoxOk 9
      ⟨334, 335, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_8 :
    b6q1_03bbb_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_9 :
    b6q1_03bbb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_10 :
    b6q1_03bbb_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_11 :
    b6q1_03bbb_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_12 :
    b6q1_03bbb_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_13 :
    b6q1_03bbb_odBoxOk 9
      ⟨678, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_14 :
    b6q1_03bbb_odBoxOk 9
      ⟨679, 680, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_15 :
    b6q1_03bbb_odBoxOk 9
      ⟨1360, 1361, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_16 :
    b6q1_03bbb_odBoxOk 9
      ⟨1361, 1363, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_17 :
    b6q1_03bbb_odBoxOk 9
      ⟨1363, 1365, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_18 :
    b6q1_03bbb_odBoxOk 9
      ⟨1365, 1367, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_19 :
    b6q1_03bbb_odBoxOk 9
      ⟨1367, 1369, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_20 :
    b6q1_03bbb_odBoxOk 9
      ⟨1369, 1373, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_21 :
    b6q1_03bbb_odBoxOk 9
      ⟨1373, 1377, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_22 :
    b6q1_03bbb_odBoxOk 9
      ⟨1377, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_23 :
    b6q1_03bbb_odBoxOk 9
      ⟨1381, 1389, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_24 :
    b6q1_03bbb_odBoxOk 9
      ⟨1389, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_25 :
    b6q1_03bbb_odBoxOk 9
      ⟨1397, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_26 :
    b6q1_03bbb_odBoxOk 9
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_27 :
    b6q1_03bbb_odBoxOk 9
      ⟨1413, 1429, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_28 :
    b6q1_03bbb_odBoxOk 9
      ⟨1429, 1445, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_29 :
    b6q1_03bbb_odBoxOk 9
      ⟨1445, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_30 :
    b6q1_03bbb_odBoxOk 9
      ⟨1461, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_31 :
    b6q1_03bbb_odBoxOk 9
      ⟨1477, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_32 :
    b6q1_03bbb_odBoxOk 9
      ⟨1493, 1509, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_33 :
    b6q1_03bbb_odBoxOk 9
      ⟨1509, 1541, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_34 :
    b6q1_03bbb_odBoxOk 9
      ⟨1541, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_35 :
    b6q1_03bbb_odBoxOk 9
      ⟨1573, 1605, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_36 :
    b6q1_03bbb_odBoxOk 9
      ⟨1605, 1637, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_37 :
    b6q1_03bbb_odBoxOk 9
      ⟨1637, 1669, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_38 :
    b6q1_03bbb_odBoxOk 9
      ⟨1669, 1701, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_39 :
    b6q1_03bbb_odBoxOk 9
      ⟨1701, 1733, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_40 :
    b6q1_03bbb_odBoxOk 9
      ⟨1733, 1765, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_41 :
    b6q1_03bbb_odBoxOk 9
      ⟨1765, 1797, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_42 :
    b6q1_03bbb_odBoxOk 9
      ⟨1797, 1861, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_43 :
    b6q1_03bbb_odBoxOk 9
      ⟨1861, 1925, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_44 :
    b6q1_03bbb_odBoxOk 9
      ⟨1925, 1989, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_45 :
    b6q1_03bbb_odBoxOk 9
      ⟨1989, 2053, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_46 :
    b6q1_03bbb_odBoxOk 9
      ⟨2053, 2117, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_47 :
    b6q1_03bbb_odBoxOk 9
      ⟨2117, 2181, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_48 :
    b6q1_03bbb_odBoxOk 9
      ⟨2181, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_49 :
    b6q1_03bbb_odBoxOk 9
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_50 :
    b6q1_03bbb_odBoxOk 9
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_51 :
    b6q1_03bbb_odBoxOk 9
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_52 :
    b6q1_03bbb_odBoxOk 9
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_53 :
    b6q1_03bbb_odBoxOk 9
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_54 :
    b6q1_03bbb_odBoxOk 9
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_55 :
    b6q1_03bbb_odBoxOk 9
      ⟨2629, 2693, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_56 :
    b6q1_03bbb_odBoxOk 9
      ⟨2693, 2757, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_57 :
    b6q1_03bbb_odBoxOk 9
      ⟨2757, 2821, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_58 :
    b6q1_03bbb_odBoxOk 9
      ⟨2821, 2885, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_59 :
    b6q1_03bbb_odBoxOk 9
      ⟨2885, 3013, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_60 :
    b6q1_03bbb_odBoxOk 9
      ⟨3013, 3141, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_61 :
    b6q1_03bbb_odBoxOk 9
      ⟨3141, 3269, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_62 :
    b6q1_03bbb_odBoxOk 9
      ⟨3269, 3397, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_63 :
    b6q1_03bbb_odBoxOk 9
      ⟨3397, 3525, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_64 :
    b6q1_03bbb_odBoxOk 9
      ⟨3525, 3653, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_65 :
    b6q1_03bbb_odBoxOk 9
      ⟨3653, 3781, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_66 :
    b6q1_03bbb_odBoxOk 9
      ⟨3781, 3909, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_67 :
    b6q1_03bbb_odBoxOk 9
      ⟨3909, 4037, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_68 :
    b6q1_03bbb_odBoxOk 9
      ⟨4037, 4165, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_69 :
    b6q1_03bbb_odBoxOk 9
      ⟨4165, 4293, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_70 :
    b6q1_03bbb_odBoxOk 9
      ⟨4293, 4421, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_71 :
    b6q1_03bbb_odBoxOk 9
      ⟨4421, 4549, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_72 :
    b6q1_03bbb_odBoxOk 9
      ⟨4549, 4677, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_73 :
    b6q1_03bbb_odBoxOk 9
      ⟨4677, 4805, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_74 :
    b6q1_03bbb_odBoxOk 9
      ⟨4805, 4933, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_75 :
    b6q1_03bbb_odBoxOk 9
      ⟨4933, 5061, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_76 :
    b6q1_03bbb_odBoxOk 9
      ⟨5061, 5317, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_77 :
    b6q1_03bbb_odBoxOk 9
      ⟨5317, 5573, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_78 :
    b6q1_03bbb_odBoxOk 9
      ⟨5573, 5829, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_79 :
    b6q1_03bbb_odBoxOk 9
      ⟨11658, 11973, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_80 :
    b6q1_03bbb_odBoxOk 9
      ⟨11973, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 9
      48 1
      3013 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 9
      48 1
      10 1 (b6q1_03bbb_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_59 <|
  hr
private theorem b6q1_03bbb_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 9
      48 1
      3013 128 b6q1_03bbb_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od9_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bbb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 9
      48 1
      10 1 b6q1_03bbb_od9_boxes = true :=
  b6q1_03bbb_od9_ok_s0 <|
  b6q1_03bbb_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
