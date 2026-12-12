/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od9_0 :
    m9t07s_03bba_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_1 :
    m9t07s_03bba_odBoxOk 9
      ⟨161, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_2 :
    m9t07s_03bba_odBoxOk 9
      ⟨163, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_3 :
    m9t07s_03bba_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_4 :
    m9t07s_03bba_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_5 :
    m9t07s_03bba_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_6 :
    m9t07s_03bba_odBoxOk 9
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_7 :
    m9t07s_03bba_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_8 :
    m9t07s_03bba_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_9 :
    m9t07s_03bba_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_10 :
    m9t07s_03bba_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_11 :
    m9t07s_03bba_odBoxOk 9
      ⟨683, 684, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_12 :
    m9t07s_03bba_odBoxOk 9
      ⟨1368, 1369, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_13 :
    m9t07s_03bba_odBoxOk 9
      ⟨1369, 1370, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_14 :
    m9t07s_03bba_odBoxOk 9
      ⟨1370, 1371, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_15 :
    m9t07s_03bba_odBoxOk 9
      ⟨1371, 1373, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_16 :
    m9t07s_03bba_odBoxOk 9
      ⟨1373, 1375, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_17 :
    m9t07s_03bba_odBoxOk 9
      ⟨1375, 1379, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_18 :
    m9t07s_03bba_odBoxOk 9
      ⟨1379, 1383, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_19 :
    m9t07s_03bba_odBoxOk 9
      ⟨1383, 1391, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_20 :
    m9t07s_03bba_odBoxOk 9
      ⟨1391, 1399, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_21 :
    m9t07s_03bba_odBoxOk 9
      ⟨1399, 1407, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_22 :
    m9t07s_03bba_odBoxOk 9
      ⟨1407, 1423, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_23 :
    m9t07s_03bba_odBoxOk 9
      ⟨1423, 1439, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_24 :
    m9t07s_03bba_odBoxOk 9
      ⟨1439, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_25 :
    m9t07s_03bba_odBoxOk 9
      ⟨1455, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_26 :
    m9t07s_03bba_odBoxOk 9
      ⟨1471, 1487, 128, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_27 :
    m9t07s_03bba_odBoxOk 9
      ⟨1487, 1519, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_28 :
    m9t07s_03bba_odBoxOk 9
      ⟨1519, 1551, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_29 :
    m9t07s_03bba_odBoxOk 9
      ⟨1551, 1583, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_30 :
    m9t07s_03bba_odBoxOk 9
      ⟨1583, 1615, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_31 :
    m9t07s_03bba_odBoxOk 9
      ⟨1615, 1647, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_32 :
    m9t07s_03bba_odBoxOk 9
      ⟨1647, 1679, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_33 :
    m9t07s_03bba_odBoxOk 9
      ⟨1679, 1743, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_34 :
    m9t07s_03bba_odBoxOk 9
      ⟨1743, 1807, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_35 :
    m9t07s_03bba_odBoxOk 9
      ⟨1807, 1871, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_36 :
    m9t07s_03bba_odBoxOk 9
      ⟨1871, 1935, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_37 :
    m9t07s_03bba_odBoxOk 9
      ⟨1935, 1999, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_38 :
    m9t07s_03bba_odBoxOk 9
      ⟨1999, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_39 :
    m9t07s_03bba_odBoxOk 9
      ⟨2063, 2127, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_40 :
    m9t07s_03bba_odBoxOk 9
      ⟨2127, 2191, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_41 :
    m9t07s_03bba_odBoxOk 9
      ⟨2191, 2255, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_42 :
    m9t07s_03bba_odBoxOk 9
      ⟨2255, 2319, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_43 :
    m9t07s_03bba_odBoxOk 9
      ⟨2319, 2383, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_44 :
    m9t07s_03bba_odBoxOk 9
      ⟨2383, 2447, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_45 :
    m9t07s_03bba_odBoxOk 9
      ⟨2447, 2575, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_46 :
    m9t07s_03bba_odBoxOk 9
      ⟨2575, 2703, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_47 :
    m9t07s_03bba_odBoxOk 9
      ⟨2703, 2831, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_48 :
    m9t07s_03bba_odBoxOk 9
      ⟨2831, 2959, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_49 :
    m9t07s_03bba_odBoxOk 9
      ⟨2959, 3087, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_50 :
    m9t07s_03bba_odBoxOk 9
      ⟨3087, 3215, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_51 :
    m9t07s_03bba_odBoxOk 9
      ⟨3215, 3343, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_52 :
    m9t07s_03bba_odBoxOk 9
      ⟨3343, 3471, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_53 :
    m9t07s_03bba_odBoxOk 9
      ⟨3471, 3599, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_54 :
    m9t07s_03bba_odBoxOk 9
      ⟨3599, 3727, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_55 :
    m9t07s_03bba_odBoxOk 9
      ⟨3727, 3855, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_56 :
    m9t07s_03bba_odBoxOk 9
      ⟨3855, 3983, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_57 :
    m9t07s_03bba_odBoxOk 9
      ⟨3983, 4111, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_58 :
    m9t07s_03bba_odBoxOk 9
      ⟨4111, 4367, 128, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_59 :
    m9t07s_03bba_odBoxOk 9
      ⟨4367, 4623, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_60 :
    m9t07s_03bba_odBoxOk 9
      ⟨4623, 4879, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_61 :
    m9t07s_03bba_odBoxOk 9
      ⟨4879, 5135, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_62 :
    m9t07s_03bba_odBoxOk 9
      ⟨5135, 5391, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_63 :
    m9t07s_03bba_odBoxOk 9
      ⟨5391, 5647, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_64 :
    m9t07s_03bba_odBoxOk 9
      ⟨11294, 11791, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od9_65 :
    m9t07s_03bba_odBoxOk 9
      ⟨11791, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07s_03bba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 9
      48 1 10 1 m9t07s_03bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od9_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
