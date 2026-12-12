/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 9 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od9_0 :
    b4_00ababb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_1 :
    b4_00ababb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_2 :
    b4_00ababb_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_3 :
    b4_00ababb_odBoxOk 9
      ⟨163, 164, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_4 :
    b4_00ababb_odBoxOk 9
      ⟨328, 329, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_5 :
    b4_00ababb_odBoxOk 9
      ⟨329, 330, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_6 :
    b4_00ababb_odBoxOk 9
      ⟨330, 331, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_7 :
    b4_00ababb_odBoxOk 9
      ⟨331, 332, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_8 :
    b4_00ababb_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_9 :
    b4_00ababb_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_10 :
    b4_00ababb_odBoxOk 9
      ⟨334, 335, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_11 :
    b4_00ababb_odBoxOk 9
      ⟨335, 337, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_12 :
    b4_00ababb_odBoxOk 9
      ⟨337, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_13 :
    b4_00ababb_odBoxOk 9
      ⟨339, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_14 :
    b4_00ababb_odBoxOk 9
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_15 :
    b4_00ababb_odBoxOk 9
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_16 :
    b4_00ababb_odBoxOk 9
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_17 :
    b4_00ababb_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_18 :
    b4_00ababb_odBoxOk 9
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_19 :
    b4_00ababb_odBoxOk 9
      ⟨351, 355, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_20 :
    b4_00ababb_odBoxOk 9
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_21 :
    b4_00ababb_odBoxOk 9
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_22 :
    b4_00ababb_odBoxOk 9
      ⟨363, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_23 :
    b4_00ababb_odBoxOk 9
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_24 :
    b4_00ababb_odBoxOk 9
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_25 :
    b4_00ababb_odBoxOk 9
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_26 :
    b4_00ababb_odBoxOk 9
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_27 :
    b4_00ababb_odBoxOk 9
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_28 :
    b4_00ababb_odBoxOk 9
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_29 :
    b4_00ababb_odBoxOk 9
      ⟨391, 399, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_30 :
    b4_00ababb_odBoxOk 9
      ⟨399, 407, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_31 :
    b4_00ababb_odBoxOk 9
      ⟨407, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_32 :
    b4_00ababb_odBoxOk 9
      ⟨415, 423, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_33 :
    b4_00ababb_odBoxOk 9
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_34 :
    b4_00ababb_odBoxOk 9
      ⟨431, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_35 :
    b4_00ababb_odBoxOk 9
      ⟨439, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_36 :
    b4_00ababb_odBoxOk 9
      ⟨447, 455, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_37 :
    b4_00ababb_odBoxOk 9
      ⟨455, 463, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_38 :
    b4_00ababb_odBoxOk 9
      ⟨463, 471, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_39 :
    b4_00ababb_odBoxOk 9
      ⟨471, 479, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_40 :
    b4_00ababb_odBoxOk 9
      ⟨479, 495, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_41 :
    b4_00ababb_odBoxOk 9
      ⟨495, 511, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_42 :
    b4_00ababb_odBoxOk 9
      ⟨511, 527, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_43 :
    b4_00ababb_odBoxOk 9
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_44 :
    b4_00ababb_odBoxOk 9
      ⟨543, 559, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_45 :
    b4_00ababb_odBoxOk 9
      ⟨559, 575, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_46 :
    b4_00ababb_odBoxOk 9
      ⟨575, 591, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_47 :
    b4_00ababb_odBoxOk 9
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_48 :
    b4_00ababb_odBoxOk 9
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_49 :
    b4_00ababb_odBoxOk 9
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_50 :
    b4_00ababb_odBoxOk 9
      ⟨639, 671, 32, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_51 :
    b4_00ababb_odBoxOk 9
      ⟨671, 703, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_52 :
    b4_00ababb_odBoxOk 9
      ⟨703, 735, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_53 :
    b4_00ababb_odBoxOk 9
      ⟨735, 767, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_54 :
    b4_00ababb_odBoxOk 9
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_55 :
    b4_00ababb_odBoxOk 9
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_56 :
    b4_00ababb_odBoxOk 9
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_57 :
    b4_00ababb_odBoxOk 9
      ⟨863, 895, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_58 :
    b4_00ababb_odBoxOk 9
      ⟨895, 927, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_59 :
    b4_00ababb_odBoxOk 9
      ⟨927, 991, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_60 :
    b4_00ababb_odBoxOk 9
      ⟨991, 1055, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_61 :
    b4_00ababb_odBoxOk 9
      ⟨1055, 1119, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_62 :
    b4_00ababb_odBoxOk 9
      ⟨1119, 1183, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_63 :
    b4_00ababb_odBoxOk 9
      ⟨1183, 1247, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_64 :
    b4_00ababb_odBoxOk 9
      ⟨1247, 1311, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_65 :
    b4_00ababb_odBoxOk 9
      ⟨1311, 1375, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_66 :
    b4_00ababb_odBoxOk 9
      ⟨1375, 1439, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od9_67 :
    b4_00ababb_odBoxOk 9
      ⟨1439, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 9
      48 1 10 1 b4_00ababb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od9_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
