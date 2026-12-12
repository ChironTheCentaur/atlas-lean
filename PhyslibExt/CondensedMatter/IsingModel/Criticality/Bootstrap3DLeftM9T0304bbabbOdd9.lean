/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbabbCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.388125,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t03_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbabb_od9_0 :
    m9t03_04bbabb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_1 :
    m9t03_04bbabb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_2 :
    m9t03_04bbabb_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_3 :
    m9t03_04bbabb_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_4 :
    m9t03_04bbabb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_5 :
    m9t03_04bbabb_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_6 :
    m9t03_04bbabb_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_7 :
    m9t03_04bbabb_odBoxOk 9
      ⟨167, 168, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_8 :
    m9t03_04bbabb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_9 :
    m9t03_04bbabb_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_10 :
    m9t03_04bbabb_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_11 :
    m9t03_04bbabb_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_12 :
    m9t03_04bbabb_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_13 :
    m9t03_04bbabb_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_14 :
    m9t03_04bbabb_odBoxOk 9
      ⟨681, 683, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_15 :
    m9t03_04bbabb_odBoxOk 9
      ⟨683, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_16 :
    m9t03_04bbabb_odBoxOk 9
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_17 :
    m9t03_04bbabb_odBoxOk 9
      ⟨687, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_18 :
    m9t03_04bbabb_odBoxOk 9
      ⟨689, 693, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_19 :
    m9t03_04bbabb_odBoxOk 9
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_20 :
    m9t03_04bbabb_odBoxOk 9
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_21 :
    m9t03_04bbabb_odBoxOk 9
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_22 :
    m9t03_04bbabb_odBoxOk 9
      ⟨705, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_23 :
    m9t03_04bbabb_odBoxOk 9
      ⟨713, 721, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_24 :
    m9t03_04bbabb_odBoxOk 9
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_25 :
    m9t03_04bbabb_odBoxOk 9
      ⟨729, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_26 :
    m9t03_04bbabb_odBoxOk 9
      ⟨737, 745, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_27 :
    m9t03_04bbabb_odBoxOk 9
      ⟨745, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_28 :
    m9t03_04bbabb_odBoxOk 9
      ⟨761, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_29 :
    m9t03_04bbabb_odBoxOk 9
      ⟨777, 793, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_30 :
    m9t03_04bbabb_odBoxOk 9
      ⟨793, 809, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_31 :
    m9t03_04bbabb_odBoxOk 9
      ⟨809, 825, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_32 :
    m9t03_04bbabb_odBoxOk 9
      ⟨825, 841, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_33 :
    m9t03_04bbabb_odBoxOk 9
      ⟨841, 857, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_34 :
    m9t03_04bbabb_odBoxOk 9
      ⟨857, 889, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_35 :
    m9t03_04bbabb_odBoxOk 9
      ⟨889, 921, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_36 :
    m9t03_04bbabb_odBoxOk 9
      ⟨921, 953, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_37 :
    m9t03_04bbabb_odBoxOk 9
      ⟨953, 985, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_38 :
    m9t03_04bbabb_odBoxOk 9
      ⟨985, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_39 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1017, 1049, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_40 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1049, 1081, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_41 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1081, 1113, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_42 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1113, 1145, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_43 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1145, 1177, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_44 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1177, 1209, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_45 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1209, 1241, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_46 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1241, 1305, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_47 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1305, 1369, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_48 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1369, 1433, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_49 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1433, 1497, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_50 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1497, 1561, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_51 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1561, 1625, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_52 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1625, 1689, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_53 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1689, 1753, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_54 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1753, 1817, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_55 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1817, 1881, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_56 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1881, 1945, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_57 :
    m9t03_04bbabb_odBoxOk 9
      ⟨1945, 2009, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_58 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2009, 2073, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_59 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2073, 2137, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_60 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2137, 2265, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_61 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2265, 2393, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_62 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2393, 2521, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_63 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2521, 2649, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_64 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2649, 2777, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_65 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2777, 2905, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbabb_od9_66 :
    m9t03_04bbabb_odBoxOk 9
      ⟨2905, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04bbabb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbabb_pPos m9t03_04bbabb_pNeg m9t03_04bbabb_pPosCol m9t03_04bbabb_pNegCol
      4135 4136 11105 11106 8000 9
      48 1 10 1 m9t03_04bbabb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbabb_od9_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
