/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02bCore

/-!
# Mixed Odd Chunk 9 for `[0.518225,0.5184]x[1.39985,1.399915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6r7b_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_02b_od9_0 :
    b6r7b_02b_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_1 :
    b6r7b_02b_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_2 :
    b6r7b_02b_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_3 :
    b6r7b_02b_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_4 :
    b6r7b_02b_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_5 :
    b6r7b_02b_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_6 :
    b6r7b_02b_odBoxOk 9
      ⟨167, 168, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_7 :
    b6r7b_02b_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_8 :
    b6r7b_02b_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_9 :
    b6r7b_02b_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_10 :
    b6r7b_02b_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_11 :
    b6r7b_02b_odBoxOk 9
      ⟨678, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_12 :
    b6r7b_02b_odBoxOk 9
      ⟨679, 680, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_13 :
    b6r7b_02b_odBoxOk 9
      ⟨680, 681, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_14 :
    b6r7b_02b_odBoxOk 9
      ⟨681, 682, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_15 :
    b6r7b_02b_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_16 :
    b6r7b_02b_odBoxOk 9
      ⟨683, 685, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_17 :
    b6r7b_02b_odBoxOk 9
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_18 :
    b6r7b_02b_odBoxOk 9
      ⟨687, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_19 :
    b6r7b_02b_odBoxOk 9
      ⟨689, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_20 :
    b6r7b_02b_odBoxOk 9
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_21 :
    b6r7b_02b_odBoxOk 9
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_22 :
    b6r7b_02b_odBoxOk 9
      ⟨701, 709, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_23 :
    b6r7b_02b_odBoxOk 9
      ⟨709, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_24 :
    b6r7b_02b_odBoxOk 9
      ⟨717, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_25 :
    b6r7b_02b_odBoxOk 9
      ⟨725, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_26 :
    b6r7b_02b_odBoxOk 9
      ⟨733, 741, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_27 :
    b6r7b_02b_odBoxOk 9
      ⟨741, 757, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_28 :
    b6r7b_02b_odBoxOk 9
      ⟨757, 773, 64, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_29 :
    b6r7b_02b_odBoxOk 9
      ⟨773, 789, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_30 :
    b6r7b_02b_odBoxOk 9
      ⟨789, 805, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_31 :
    b6r7b_02b_odBoxOk 9
      ⟨805, 821, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_32 :
    b6r7b_02b_odBoxOk 9
      ⟨821, 837, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_33 :
    b6r7b_02b_odBoxOk 9
      ⟨837, 853, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_34 :
    b6r7b_02b_odBoxOk 9
      ⟨853, 885, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_35 :
    b6r7b_02b_odBoxOk 9
      ⟨885, 917, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_36 :
    b6r7b_02b_odBoxOk 9
      ⟨917, 949, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_37 :
    b6r7b_02b_odBoxOk 9
      ⟨949, 981, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_38 :
    b6r7b_02b_odBoxOk 9
      ⟨981, 1013, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_39 :
    b6r7b_02b_odBoxOk 9
      ⟨1013, 1045, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_40 :
    b6r7b_02b_odBoxOk 9
      ⟨1045, 1077, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_41 :
    b6r7b_02b_odBoxOk 9
      ⟨1077, 1109, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_42 :
    b6r7b_02b_odBoxOk 9
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_43 :
    b6r7b_02b_odBoxOk 9
      ⟨1141, 1173, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_44 :
    b6r7b_02b_odBoxOk 9
      ⟨1173, 1205, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_45 :
    b6r7b_02b_odBoxOk 9
      ⟨1205, 1237, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_46 :
    b6r7b_02b_odBoxOk 9
      ⟨1237, 1269, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_47 :
    b6r7b_02b_odBoxOk 9
      ⟨1269, 1333, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_48 :
    b6r7b_02b_odBoxOk 9
      ⟨1333, 1397, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_49 :
    b6r7b_02b_odBoxOk 9
      ⟨1397, 1461, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_50 :
    b6r7b_02b_odBoxOk 9
      ⟨1461, 1525, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_51 :
    b6r7b_02b_odBoxOk 9
      ⟨1525, 1589, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_52 :
    b6r7b_02b_odBoxOk 9
      ⟨1589, 1653, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_53 :
    b6r7b_02b_odBoxOk 9
      ⟨1653, 1717, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_54 :
    b6r7b_02b_odBoxOk 9
      ⟨1717, 1781, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_55 :
    b6r7b_02b_odBoxOk 9
      ⟨1781, 1845, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_56 :
    b6r7b_02b_odBoxOk 9
      ⟨1845, 1909, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_57 :
    b6r7b_02b_odBoxOk 9
      ⟨1909, 1973, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_58 :
    b6r7b_02b_odBoxOk 9
      ⟨1973, 2037, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_59 :
    b6r7b_02b_odBoxOk 9
      ⟨2037, 2101, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_60 :
    b6r7b_02b_odBoxOk 9
      ⟨2101, 2229, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_61 :
    b6r7b_02b_odBoxOk 9
      ⟨2229, 2357, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_62 :
    b6r7b_02b_odBoxOk 9
      ⟨2357, 2485, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_63 :
    b6r7b_02b_odBoxOk 9
      ⟨2485, 2613, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_64 :
    b6r7b_02b_odBoxOk 9
      ⟨2613, 2741, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_65 :
    b6r7b_02b_odBoxOk 9
      ⟨2741, 2869, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_66 :
    b6r7b_02b_odBoxOk 9
      ⟨5738, 5941, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od9_67 :
    b6r7b_02b_odBoxOk 9
      ⟨5941, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r7b_02b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 9
      48 1 10 1 b6r7b_02b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od9_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
