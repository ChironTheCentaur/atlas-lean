/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U02Core

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.517]x[1.392,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t04u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04u_02_od9_0 :
    m9t04u_02_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_1 :
    m9t04u_02_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_2 :
    m9t04u_02_odBoxOk 9
      ⟨81, 82, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_3 :
    m9t04u_02_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_4 :
    m9t04u_02_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_5 :
    m9t04u_02_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_6 :
    m9t04u_02_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_7 :
    m9t04u_02_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_8 :
    m9t04u_02_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_9 :
    m9t04u_02_odBoxOk 9
      ⟨338, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_10 :
    m9t04u_02_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_11 :
    m9t04u_02_odBoxOk 9
      ⟨679, 680, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_12 :
    m9t04u_02_odBoxOk 9
      ⟨680, 681, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_13 :
    m9t04u_02_odBoxOk 9
      ⟨1362, 1363, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_14 :
    m9t04u_02_odBoxOk 9
      ⟨1363, 1365, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_15 :
    m9t04u_02_odBoxOk 9
      ⟨1365, 1367, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_16 :
    m9t04u_02_odBoxOk 9
      ⟨1367, 1369, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_17 :
    m9t04u_02_odBoxOk 9
      ⟨1369, 1373, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_18 :
    m9t04u_02_odBoxOk 9
      ⟨1373, 1377, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_19 :
    m9t04u_02_odBoxOk 9
      ⟨1377, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_20 :
    m9t04u_02_odBoxOk 9
      ⟨1381, 1389, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_21 :
    m9t04u_02_odBoxOk 9
      ⟨1389, 1397, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_22 :
    m9t04u_02_odBoxOk 9
      ⟨1397, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_23 :
    m9t04u_02_odBoxOk 9
      ⟨1405, 1421, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_24 :
    m9t04u_02_odBoxOk 9
      ⟨1421, 1437, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_25 :
    m9t04u_02_odBoxOk 9
      ⟨1437, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_26 :
    m9t04u_02_odBoxOk 9
      ⟨1453, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_27 :
    m9t04u_02_odBoxOk 9
      ⟨1469, 1485, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_28 :
    m9t04u_02_odBoxOk 9
      ⟨1485, 1517, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_29 :
    m9t04u_02_odBoxOk 9
      ⟨1517, 1549, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_30 :
    m9t04u_02_odBoxOk 9
      ⟨1549, 1581, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_31 :
    m9t04u_02_odBoxOk 9
      ⟨1581, 1613, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_32 :
    m9t04u_02_odBoxOk 9
      ⟨1613, 1645, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_33 :
    m9t04u_02_odBoxOk 9
      ⟨1645, 1677, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_34 :
    m9t04u_02_odBoxOk 9
      ⟨1677, 1709, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_35 :
    m9t04u_02_odBoxOk 9
      ⟨1709, 1773, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_36 :
    m9t04u_02_odBoxOk 9
      ⟨1773, 1837, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_37 :
    m9t04u_02_odBoxOk 9
      ⟨1837, 1901, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_38 :
    m9t04u_02_odBoxOk 9
      ⟨1901, 1965, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_39 :
    m9t04u_02_odBoxOk 9
      ⟨1965, 2029, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_40 :
    m9t04u_02_odBoxOk 9
      ⟨2029, 2093, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_41 :
    m9t04u_02_odBoxOk 9
      ⟨2093, 2157, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_42 :
    m9t04u_02_odBoxOk 9
      ⟨2157, 2221, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_43 :
    m9t04u_02_odBoxOk 9
      ⟨2221, 2285, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_44 :
    m9t04u_02_odBoxOk 9
      ⟨2285, 2349, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_45 :
    m9t04u_02_odBoxOk 9
      ⟨2349, 2413, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_46 :
    m9t04u_02_odBoxOk 9
      ⟨2413, 2541, 128, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_47 :
    m9t04u_02_odBoxOk 9
      ⟨2541, 2669, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_48 :
    m9t04u_02_odBoxOk 9
      ⟨2669, 2797, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_49 :
    m9t04u_02_odBoxOk 9
      ⟨2797, 2925, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_50 :
    m9t04u_02_odBoxOk 9
      ⟨2925, 3053, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_51 :
    m9t04u_02_odBoxOk 9
      ⟨3053, 3181, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_52 :
    m9t04u_02_odBoxOk 9
      ⟨3181, 3309, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_53 :
    m9t04u_02_odBoxOk 9
      ⟨3309, 3437, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_54 :
    m9t04u_02_odBoxOk 9
      ⟨3437, 3565, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_55 :
    m9t04u_02_odBoxOk 9
      ⟨3565, 3693, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_56 :
    m9t04u_02_odBoxOk 9
      ⟨3693, 3821, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_57 :
    m9t04u_02_odBoxOk 9
      ⟨3821, 3949, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_58 :
    m9t04u_02_odBoxOk 9
      ⟨3949, 4077, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_59 :
    m9t04u_02_odBoxOk 9
      ⟨4077, 4205, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_60 :
    m9t04u_02_odBoxOk 9
      ⟨4205, 4333, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_61 :
    m9t04u_02_odBoxOk 9
      ⟨4333, 4589, 128, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_62 :
    m9t04u_02_odBoxOk 9
      ⟨4589, 4845, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_63 :
    m9t04u_02_odBoxOk 9
      ⟨4845, 5101, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_64 :
    m9t04u_02_odBoxOk 9
      ⟨5101, 5357, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_65 :
    m9t04u_02_odBoxOk 9
      ⟨5357, 5613, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_66 :
    m9t04u_02_odBoxOk 9
      ⟨5613, 5869, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_02_od9_67 :
    m9t04u_02_odBoxOk 9
      ⟨5869, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04u_02_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_02_pPos m9t04u_02_pNeg m9t04u_02_pPosCol m9t04u_02_pNegCol
      2066 2068 5568 5569 4000 9
      48 1 10 1 m9t04u_02_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_02_od9_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
