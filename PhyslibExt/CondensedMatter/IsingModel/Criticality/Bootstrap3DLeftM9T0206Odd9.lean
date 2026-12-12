/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0206Core

/-!
# Mixed Odd Chunk 9 for `[0.516,0.517]x[1.387,1.3875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t02_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_06_od9_0 :
    m9t02_06_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_1 :
    m9t02_06_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_2 :
    m9t02_06_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_3 :
    m9t02_06_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_4 :
    m9t02_06_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_5 :
    m9t02_06_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_6 :
    m9t02_06_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_7 :
    m9t02_06_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_8 :
    m9t02_06_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_9 :
    m9t02_06_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_10 :
    m9t02_06_odBoxOk 9
      ⟨337, 338, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_11 :
    m9t02_06_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_12 :
    m9t02_06_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_13 :
    m9t02_06_odBoxOk 9
      ⟨678, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_14 :
    m9t02_06_odBoxOk 9
      ⟨679, 680, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_15 :
    m9t02_06_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_16 :
    m9t02_06_odBoxOk 9
      ⟨681, 683, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_17 :
    m9t02_06_odBoxOk 9
      ⟨683, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_18 :
    m9t02_06_odBoxOk 9
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_19 :
    m9t02_06_odBoxOk 9
      ⟨687, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_20 :
    m9t02_06_odBoxOk 9
      ⟨689, 693, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_21 :
    m9t02_06_odBoxOk 9
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_22 :
    m9t02_06_odBoxOk 9
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_23 :
    m9t02_06_odBoxOk 9
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_24 :
    m9t02_06_odBoxOk 9
      ⟨705, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_25 :
    m9t02_06_odBoxOk 9
      ⟨713, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_26 :
    m9t02_06_odBoxOk 9
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_27 :
    m9t02_06_odBoxOk 9
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_28 :
    m9t02_06_odBoxOk 9
      ⟨737, 745, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_29 :
    m9t02_06_odBoxOk 9
      ⟨745, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_30 :
    m9t02_06_odBoxOk 9
      ⟨761, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_31 :
    m9t02_06_odBoxOk 9
      ⟨777, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_32 :
    m9t02_06_odBoxOk 9
      ⟨793, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_33 :
    m9t02_06_odBoxOk 9
      ⟨809, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_34 :
    m9t02_06_odBoxOk 9
      ⟨825, 841, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_35 :
    m9t02_06_odBoxOk 9
      ⟨841, 857, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_36 :
    m9t02_06_odBoxOk 9
      ⟨857, 873, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_37 :
    m9t02_06_odBoxOk 9
      ⟨873, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_38 :
    m9t02_06_odBoxOk 9
      ⟨905, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_39 :
    m9t02_06_odBoxOk 9
      ⟨937, 969, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_40 :
    m9t02_06_odBoxOk 9
      ⟨969, 1001, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_41 :
    m9t02_06_odBoxOk 9
      ⟨1001, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_42 :
    m9t02_06_odBoxOk 9
      ⟨1033, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_43 :
    m9t02_06_odBoxOk 9
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_44 :
    m9t02_06_odBoxOk 9
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_45 :
    m9t02_06_odBoxOk 9
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_46 :
    m9t02_06_odBoxOk 9
      ⟨1161, 1193, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_47 :
    m9t02_06_odBoxOk 9
      ⟨1193, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_48 :
    m9t02_06_odBoxOk 9
      ⟨1225, 1257, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_49 :
    m9t02_06_odBoxOk 9
      ⟨1257, 1289, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_50 :
    m9t02_06_odBoxOk 9
      ⟨1289, 1321, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_51 :
    m9t02_06_odBoxOk 9
      ⟨1321, 1385, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_52 :
    m9t02_06_odBoxOk 9
      ⟨1385, 1449, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_53 :
    m9t02_06_odBoxOk 9
      ⟨1449, 1513, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_54 :
    m9t02_06_odBoxOk 9
      ⟨1513, 1577, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_55 :
    m9t02_06_odBoxOk 9
      ⟨1577, 1641, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_56 :
    m9t02_06_odBoxOk 9
      ⟨1641, 1705, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_57 :
    m9t02_06_odBoxOk 9
      ⟨1705, 1769, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_58 :
    m9t02_06_odBoxOk 9
      ⟨1769, 1833, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_59 :
    m9t02_06_odBoxOk 9
      ⟨1833, 1897, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_60 :
    m9t02_06_odBoxOk 9
      ⟨1897, 1961, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_61 :
    m9t02_06_odBoxOk 9
      ⟨1961, 2025, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_62 :
    m9t02_06_odBoxOk 9
      ⟨2025, 2089, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_63 :
    m9t02_06_odBoxOk 9
      ⟨2089, 2153, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_64 :
    m9t02_06_odBoxOk 9
      ⟨2153, 2217, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_65 :
    m9t02_06_odBoxOk 9
      ⟨2217, 2345, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_66 :
    m9t02_06_odBoxOk 9
      ⟨2345, 2473, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_67 :
    m9t02_06_odBoxOk 9
      ⟨2473, 2601, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_68 :
    m9t02_06_odBoxOk 9
      ⟨2601, 2729, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_69 :
    m9t02_06_odBoxOk 9
      ⟨2729, 2857, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_70 :
    m9t02_06_odBoxOk 9
      ⟨5714, 5929, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od9_71 :
    m9t02_06_odBoxOk 9
      ⟨5929, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t02_06_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 9
      48 1 10 1 m9t02_06_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od9_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
