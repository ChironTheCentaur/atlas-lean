/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1107Core

/-!
# Mixed Odd Chunk 9 for `[0.516,0.517]x[1.4055,1.406]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t11_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_07_od9_0 :
    m9t11_07_odBoxOk 9
      ⟨80, 81, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_1 :
    m9t11_07_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_2 :
    m9t11_07_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_3 :
    m9t11_07_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_4 :
    m9t11_07_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_5 :
    m9t11_07_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_6 :
    m9t11_07_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_7 :
    m9t11_07_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_8 :
    m9t11_07_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_9 :
    m9t11_07_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_10 :
    m9t11_07_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_11 :
    m9t11_07_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_12 :
    m9t11_07_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_13 :
    m9t11_07_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_14 :
    m9t11_07_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_15 :
    m9t11_07_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_16 :
    m9t11_07_odBoxOk 9
      ⟨683, 685, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_17 :
    m9t11_07_odBoxOk 9
      ⟨685, 687, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_18 :
    m9t11_07_odBoxOk 9
      ⟨687, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_19 :
    m9t11_07_odBoxOk 9
      ⟨689, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_20 :
    m9t11_07_odBoxOk 9
      ⟨691, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_21 :
    m9t11_07_odBoxOk 9
      ⟨693, 697, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_22 :
    m9t11_07_odBoxOk 9
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_23 :
    m9t11_07_odBoxOk 9
      ⟨701, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_24 :
    m9t11_07_odBoxOk 9
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_25 :
    m9t11_07_odBoxOk 9
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_26 :
    m9t11_07_odBoxOk 9
      ⟨713, 721, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_27 :
    m9t11_07_odBoxOk 9
      ⟨721, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_28 :
    m9t11_07_odBoxOk 9
      ⟨729, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_29 :
    m9t11_07_odBoxOk 9
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_30 :
    m9t11_07_odBoxOk 9
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_31 :
    m9t11_07_odBoxOk 9
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_32 :
    m9t11_07_odBoxOk 9
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_33 :
    m9t11_07_odBoxOk 9
      ⟨769, 785, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_34 :
    m9t11_07_odBoxOk 9
      ⟨785, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_35 :
    m9t11_07_odBoxOk 9
      ⟨801, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_36 :
    m9t11_07_odBoxOk 9
      ⟨817, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_37 :
    m9t11_07_odBoxOk 9
      ⟨833, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_38 :
    m9t11_07_odBoxOk 9
      ⟨849, 865, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_39 :
    m9t11_07_odBoxOk 9
      ⟨865, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_40 :
    m9t11_07_odBoxOk 9
      ⟨881, 913, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_41 :
    m9t11_07_odBoxOk 9
      ⟨913, 945, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_42 :
    m9t11_07_odBoxOk 9
      ⟨945, 977, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_43 :
    m9t11_07_odBoxOk 9
      ⟨977, 1009, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_44 :
    m9t11_07_odBoxOk 9
      ⟨1009, 1041, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_45 :
    m9t11_07_odBoxOk 9
      ⟨1041, 1073, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_46 :
    m9t11_07_odBoxOk 9
      ⟨1073, 1105, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_47 :
    m9t11_07_odBoxOk 9
      ⟨1105, 1169, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_48 :
    m9t11_07_odBoxOk 9
      ⟨1169, 1233, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_49 :
    m9t11_07_odBoxOk 9
      ⟨1233, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_50 :
    m9t11_07_odBoxOk 9
      ⟨1297, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_51 :
    m9t11_07_odBoxOk 9
      ⟨1361, 1425, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_52 :
    m9t11_07_odBoxOk 9
      ⟨1425, 1489, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_53 :
    m9t11_07_odBoxOk 9
      ⟨1489, 1553, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_54 :
    m9t11_07_odBoxOk 9
      ⟨1553, 1681, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_55 :
    m9t11_07_odBoxOk 9
      ⟨1681, 1809, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_56 :
    m9t11_07_odBoxOk 9
      ⟨1809, 1937, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_57 :
    m9t11_07_odBoxOk 9
      ⟨1937, 2065, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_58 :
    m9t11_07_odBoxOk 9
      ⟨2065, 2193, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_59 :
    m9t11_07_odBoxOk 9
      ⟨2193, 2321, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_60 :
    m9t11_07_odBoxOk 9
      ⟨2321, 2449, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_61 :
    m9t11_07_odBoxOk 9
      ⟨2449, 2705, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_62 :
    m9t11_07_odBoxOk 9
      ⟨2705, 2961, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_07_od9_63 :
    m9t11_07_odBoxOk 9
      ⟨2961, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t11_07_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_07_pPos m9t11_07_pNeg m9t11_07_pPosCol m9t11_07_pNegCol
      1032 1034 2811 2812 2000 9
      48 1 10 1 m9t11_07_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_07_od9_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
