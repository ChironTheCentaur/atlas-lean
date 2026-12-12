/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbaCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.516875]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07q_03bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbba_od9_0 :
    m9t07q_03bbba_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_1 :
    m9t07q_03bbba_odBoxOk 9
      ⟨161, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_2 :
    m9t07q_03bbba_odBoxOk 9
      ⟨163, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_3 :
    m9t07q_03bbba_odBoxOk 9
      ⟨165, 166, 16, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_4 :
    m9t07q_03bbba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_5 :
    m9t07q_03bbba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_6 :
    m9t07q_03bbba_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_7 :
    m9t07q_03bbba_odBoxOk 9
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_8 :
    m9t07q_03bbba_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_9 :
    m9t07q_03bbba_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_10 :
    m9t07q_03bbba_odBoxOk 9
      ⟨341, 342, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_11 :
    m9t07q_03bbba_odBoxOk 9
      ⟨684, 685, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_12 :
    m9t07q_03bbba_odBoxOk 9
      ⟨685, 686, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_13 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1372, 1373, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_14 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1373, 1375, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_15 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1375, 1377, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_16 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1377, 1381, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_17 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1381, 1385, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_18 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1385, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_19 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1389, 1397, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_20 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1397, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_21 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1405, 1413, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_22 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1413, 1429, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_23 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1429, 1445, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_24 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1445, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_25 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1461, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_26 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1477, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_27 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1493, 1525, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_28 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1525, 1557, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_29 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1557, 1589, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_30 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1589, 1621, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_31 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1621, 1653, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_32 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1653, 1685, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_33 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1685, 1717, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_34 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1717, 1749, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_35 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1749, 1813, 128, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_36 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1813, 1877, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_37 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1877, 1941, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_38 :
    m9t07q_03bbba_odBoxOk 9
      ⟨1941, 2005, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_39 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2005, 2069, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_40 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2069, 2133, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_41 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2133, 2197, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_42 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2197, 2261, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_43 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2261, 2325, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_44 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2325, 2389, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_45 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2389, 2453, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_46 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2453, 2517, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_47 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2517, 2581, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_48 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2581, 2645, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_49 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2645, 2709, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_50 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2709, 2837, 128, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_51 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2837, 2965, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_52 :
    m9t07q_03bbba_odBoxOk 9
      ⟨2965, 3093, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_53 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3093, 3221, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_54 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3221, 3349, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_55 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3349, 3477, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_56 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3477, 3605, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_57 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3605, 3733, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_58 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3733, 3861, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_59 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3861, 3989, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_60 :
    m9t07q_03bbba_odBoxOk 9
      ⟨3989, 4117, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_61 :
    m9t07q_03bbba_odBoxOk 9
      ⟨4117, 4245, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_62 :
    m9t07q_03bbba_odBoxOk 9
      ⟨4245, 4373, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_63 :
    m9t07q_03bbba_odBoxOk 9
      ⟨4373, 4501, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_64 :
    m9t07q_03bbba_odBoxOk 9
      ⟨4501, 4629, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_65 :
    m9t07q_03bbba_odBoxOk 9
      ⟨4629, 4757, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_66 :
    m9t07q_03bbba_odBoxOk 9
      ⟨4757, 5013, 128, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_67 :
    m9t07q_03bbba_odBoxOk 9
      ⟨5013, 5269, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_68 :
    m9t07q_03bbba_odBoxOk 9
      ⟨5269, 5525, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_69 :
    m9t07q_03bbba_odBoxOk 9
      ⟨5525, 5781, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_70 :
    m9t07q_03bbba_odBoxOk 9
      ⟨11562, 11925, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbba_od9_71 :
    m9t07q_03bbba_odBoxOk 9
      ⟨11925, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bbba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbba_pPos m9t07q_03bbba_pNeg m9t07q_03bbba_pPosCol m9t07q_03bbba_pNegCol
      4134 4135 11186 11188 8000 9
      48 1 10 1 m9t07q_03bbba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbba_od9_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
