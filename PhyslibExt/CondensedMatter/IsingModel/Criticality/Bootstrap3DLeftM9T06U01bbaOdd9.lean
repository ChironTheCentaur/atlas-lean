/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbaCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.396,1.39625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t06u_01bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bba_od9_0 :
    m9t06u_01bba_odBoxOk 9
      ⟨80, 81, 8, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_1 :
    m9t06u_01bba_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_2 :
    m9t06u_01bba_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_3 :
    m9t06u_01bba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_4 :
    m9t06u_01bba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_5 :
    m9t06u_01bba_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_6 :
    m9t06u_01bba_odBoxOk 9
      ⟨168, 169, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_7 :
    m9t06u_01bba_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_8 :
    m9t06u_01bba_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_9 :
    m9t06u_01bba_odBoxOk 9
      ⟨340, 341, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_10 :
    m9t06u_01bba_odBoxOk 9
      ⟨682, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_11 :
    m9t06u_01bba_odBoxOk 9
      ⟨683, 684, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_12 :
    m9t06u_01bba_odBoxOk 9
      ⟨1368, 1369, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_13 :
    m9t06u_01bba_odBoxOk 9
      ⟨1369, 1370, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_14 :
    m9t06u_01bba_odBoxOk 9
      ⟨1370, 1371, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_15 :
    m9t06u_01bba_odBoxOk 9
      ⟨1371, 1373, 128, 38, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_16 :
    m9t06u_01bba_odBoxOk 9
      ⟨1373, 1375, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_17 :
    m9t06u_01bba_odBoxOk 9
      ⟨1375, 1377, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_18 :
    m9t06u_01bba_odBoxOk 9
      ⟨1377, 1381, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_19 :
    m9t06u_01bba_odBoxOk 9
      ⟨1381, 1385, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_20 :
    m9t06u_01bba_odBoxOk 9
      ⟨1385, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_21 :
    m9t06u_01bba_odBoxOk 9
      ⟨1389, 1397, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_22 :
    m9t06u_01bba_odBoxOk 9
      ⟨1397, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_23 :
    m9t06u_01bba_odBoxOk 9
      ⟨1405, 1413, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_24 :
    m9t06u_01bba_odBoxOk 9
      ⟨1413, 1429, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_25 :
    m9t06u_01bba_odBoxOk 9
      ⟨1429, 1445, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_26 :
    m9t06u_01bba_odBoxOk 9
      ⟨1445, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_27 :
    m9t06u_01bba_odBoxOk 9
      ⟨1461, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_28 :
    m9t06u_01bba_odBoxOk 9
      ⟨1477, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_29 :
    m9t06u_01bba_odBoxOk 9
      ⟨1493, 1509, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_30 :
    m9t06u_01bba_odBoxOk 9
      ⟨1509, 1541, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_31 :
    m9t06u_01bba_odBoxOk 9
      ⟨1541, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_32 :
    m9t06u_01bba_odBoxOk 9
      ⟨1573, 1605, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_33 :
    m9t06u_01bba_odBoxOk 9
      ⟨1605, 1637, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_34 :
    m9t06u_01bba_odBoxOk 9
      ⟨1637, 1669, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_35 :
    m9t06u_01bba_odBoxOk 9
      ⟨1669, 1701, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_36 :
    m9t06u_01bba_odBoxOk 9
      ⟨1701, 1733, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_37 :
    m9t06u_01bba_odBoxOk 9
      ⟨1733, 1765, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_38 :
    m9t06u_01bba_odBoxOk 9
      ⟨1765, 1797, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_39 :
    m9t06u_01bba_odBoxOk 9
      ⟨1797, 1861, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_40 :
    m9t06u_01bba_odBoxOk 9
      ⟨1861, 1925, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_41 :
    m9t06u_01bba_odBoxOk 9
      ⟨1925, 1989, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_42 :
    m9t06u_01bba_odBoxOk 9
      ⟨1989, 2053, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_43 :
    m9t06u_01bba_odBoxOk 9
      ⟨2053, 2117, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_44 :
    m9t06u_01bba_odBoxOk 9
      ⟨2117, 2181, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_45 :
    m9t06u_01bba_odBoxOk 9
      ⟨2181, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_46 :
    m9t06u_01bba_odBoxOk 9
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_47 :
    m9t06u_01bba_odBoxOk 9
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_48 :
    m9t06u_01bba_odBoxOk 9
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_49 :
    m9t06u_01bba_odBoxOk 9
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_50 :
    m9t06u_01bba_odBoxOk 9
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_51 :
    m9t06u_01bba_odBoxOk 9
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_52 :
    m9t06u_01bba_odBoxOk 9
      ⟨2629, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_53 :
    m9t06u_01bba_odBoxOk 9
      ⟨2693, 2757, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_54 :
    m9t06u_01bba_odBoxOk 9
      ⟨2757, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_55 :
    m9t06u_01bba_odBoxOk 9
      ⟨2821, 2885, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_56 :
    m9t06u_01bba_odBoxOk 9
      ⟨2885, 3013, 128, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_57 :
    m9t06u_01bba_odBoxOk 9
      ⟨3013, 3141, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_58 :
    m9t06u_01bba_odBoxOk 9
      ⟨3141, 3269, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_59 :
    m9t06u_01bba_odBoxOk 9
      ⟨3269, 3397, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_60 :
    m9t06u_01bba_odBoxOk 9
      ⟨3397, 3525, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_61 :
    m9t06u_01bba_odBoxOk 9
      ⟨3525, 3653, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_62 :
    m9t06u_01bba_odBoxOk 9
      ⟨3653, 3781, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_63 :
    m9t06u_01bba_odBoxOk 9
      ⟨3781, 3909, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_64 :
    m9t06u_01bba_odBoxOk 9
      ⟨3909, 4037, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_65 :
    m9t06u_01bba_odBoxOk 9
      ⟨4037, 4165, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_66 :
    m9t06u_01bba_odBoxOk 9
      ⟨4165, 4293, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_67 :
    m9t06u_01bba_odBoxOk 9
      ⟨4293, 4421, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_68 :
    m9t06u_01bba_odBoxOk 9
      ⟨4421, 4549, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_69 :
    m9t06u_01bba_odBoxOk 9
      ⟨4549, 4677, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_70 :
    m9t06u_01bba_odBoxOk 9
      ⟨4677, 4805, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_71 :
    m9t06u_01bba_odBoxOk 9
      ⟨4805, 5061, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_72 :
    m9t06u_01bba_odBoxOk 9
      ⟨5061, 5317, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_73 :
    m9t06u_01bba_odBoxOk 9
      ⟨5317, 5573, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_74 :
    m9t06u_01bba_odBoxOk 9
      ⟨5573, 5829, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bba_od9_75 :
    m9t06u_01bba_odBoxOk 9
      ⟨5829, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_01bba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bba_pPos m9t06u_01bba_pNeg m9t06u_01bba_pPosCol m9t06u_01bba_pNegCol
      2067 2068 5584 5585 4000 9
      48 1 10 1 m9t06u_01bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bba_od9_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
