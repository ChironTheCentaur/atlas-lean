/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1004bbaaCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.516875]x[1.402,1.40225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..10]` for `m9t10_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_04bbaa_od9_0 :
    m9t10_04bbaa_odBoxOk 9
      ⟨80, 81, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_1 :
    m9t10_04bbaa_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_2 :
    m9t10_04bbaa_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_3 :
    m9t10_04bbaa_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_4 :
    m9t10_04bbaa_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_5 :
    m9t10_04bbaa_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_6 :
    m9t10_04bbaa_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_7 :
    m9t10_04bbaa_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_8 :
    m9t10_04bbaa_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_9 :
    m9t10_04bbaa_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_10 :
    m9t10_04bbaa_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_11 :
    m9t10_04bbaa_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_12 :
    m9t10_04bbaa_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_13 :
    m9t10_04bbaa_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_14 :
    m9t10_04bbaa_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_15 :
    m9t10_04bbaa_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_16 :
    m9t10_04bbaa_odBoxOk 9
      ⟨683, 685, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_17 :
    m9t10_04bbaa_odBoxOk 9
      ⟨685, 687, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_18 :
    m9t10_04bbaa_odBoxOk 9
      ⟨687, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_19 :
    m9t10_04bbaa_odBoxOk 9
      ⟨689, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_20 :
    m9t10_04bbaa_odBoxOk 9
      ⟨691, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_21 :
    m9t10_04bbaa_odBoxOk 9
      ⟨693, 697, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_22 :
    m9t10_04bbaa_odBoxOk 9
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_23 :
    m9t10_04bbaa_odBoxOk 9
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_24 :
    m9t10_04bbaa_odBoxOk 9
      ⟨705, 709, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_25 :
    m9t10_04bbaa_odBoxOk 9
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_26 :
    m9t10_04bbaa_odBoxOk 9
      ⟨713, 721, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_27 :
    m9t10_04bbaa_odBoxOk 9
      ⟨721, 729, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_28 :
    m9t10_04bbaa_odBoxOk 9
      ⟨729, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_29 :
    m9t10_04bbaa_odBoxOk 9
      ⟨737, 745, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_30 :
    m9t10_04bbaa_odBoxOk 9
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_31 :
    m9t10_04bbaa_odBoxOk 9
      ⟨753, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_32 :
    m9t10_04bbaa_odBoxOk 9
      ⟨761, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_33 :
    m9t10_04bbaa_odBoxOk 9
      ⟨769, 785, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_34 :
    m9t10_04bbaa_odBoxOk 9
      ⟨785, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_35 :
    m9t10_04bbaa_odBoxOk 9
      ⟨801, 817, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_36 :
    m9t10_04bbaa_odBoxOk 9
      ⟨817, 833, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_37 :
    m9t10_04bbaa_odBoxOk 9
      ⟨833, 849, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_38 :
    m9t10_04bbaa_odBoxOk 9
      ⟨849, 865, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_39 :
    m9t10_04bbaa_odBoxOk 9
      ⟨865, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_40 :
    m9t10_04bbaa_odBoxOk 9
      ⟨881, 897, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_41 :
    m9t10_04bbaa_odBoxOk 9
      ⟨897, 929, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_42 :
    m9t10_04bbaa_odBoxOk 9
      ⟨929, 961, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_43 :
    m9t10_04bbaa_odBoxOk 9
      ⟨961, 993, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_44 :
    m9t10_04bbaa_odBoxOk 9
      ⟨993, 1025, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_45 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_46 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_47 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_48 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1121, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_49 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1153, 1217, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_50 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1217, 1281, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_51 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1281, 1345, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_52 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1345, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_53 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1409, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_54 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1473, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_55 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1537, 1601, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_56 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1601, 1665, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_57 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1665, 1793, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_58 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1793, 1921, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_59 :
    m9t10_04bbaa_odBoxOk 9
      ⟨1921, 2049, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_60 :
    m9t10_04bbaa_odBoxOk 9
      ⟨2049, 2177, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_61 :
    m9t10_04bbaa_odBoxOk 9
      ⟨2177, 2305, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_62 :
    m9t10_04bbaa_odBoxOk 9
      ⟨2305, 2433, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_63 :
    m9t10_04bbaa_odBoxOk 9
      ⟨2433, 2561, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_64 :
    m9t10_04bbaa_odBoxOk 9
      ⟨2561, 2689, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_65 :
    m9t10_04bbaa_odBoxOk 9
      ⟨2689, 2945, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od9_66 :
    m9t10_04bbaa_odBoxOk 9
      ⟨2945, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04bbaa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 9
      48 1 10 1 m9t10_04bbaa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od9_66 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_04bbaa_od10_0 :
    m9t10_04bbaa_odBoxOk 10
      ⟨44, 45, 4, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_1 :
    m9t10_04bbaa_odBoxOk 10
      ⟨45, 46, 4, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_2 :
    m9t10_04bbaa_odBoxOk 10
      ⟨92, 93, 8, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_3 :
    m9t10_04bbaa_odBoxOk 10
      ⟨93, 95, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_4 :
    m9t10_04bbaa_odBoxOk 10
      ⟨95, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_5 :
    m9t10_04bbaa_odBoxOk 10
      ⟨97, 99, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_6 :
    m9t10_04bbaa_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_7 :
    m9t10_04bbaa_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_8 :
    m9t10_04bbaa_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_9 :
    m9t10_04bbaa_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_10 :
    m9t10_04bbaa_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_11 :
    m9t10_04bbaa_odBoxOk 10
      ⟨109, 111, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_12 :
    m9t10_04bbaa_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_13 :
    m9t10_04bbaa_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_14 :
    m9t10_04bbaa_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_15 :
    m9t10_04bbaa_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_16 :
    m9t10_04bbaa_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_17 :
    m9t10_04bbaa_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_18 :
    m9t10_04bbaa_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_19 :
    m9t10_04bbaa_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_20 :
    m9t10_04bbaa_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_21 :
    m9t10_04bbaa_odBoxOk 10
      ⟨129, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_22 :
    m9t10_04bbaa_odBoxOk 10
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_23 :
    m9t10_04bbaa_odBoxOk 10
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_24 :
    m9t10_04bbaa_odBoxOk 10
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_25 :
    m9t10_04bbaa_odBoxOk 10
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_26 :
    m9t10_04bbaa_odBoxOk 10
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_27 :
    m9t10_04bbaa_odBoxOk 10
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_28 :
    m9t10_04bbaa_odBoxOk 10
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_29 :
    m9t10_04bbaa_odBoxOk 10
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_30 :
    m9t10_04bbaa_odBoxOk 10
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_31 :
    m9t10_04bbaa_odBoxOk 10
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_32 :
    m9t10_04bbaa_odBoxOk 10
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_33 :
    m9t10_04bbaa_odBoxOk 10
      ⟨177, 181, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_34 :
    m9t10_04bbaa_odBoxOk 10
      ⟨181, 189, 8, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_35 :
    m9t10_04bbaa_odBoxOk 10
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_36 :
    m9t10_04bbaa_odBoxOk 10
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_37 :
    m9t10_04bbaa_odBoxOk 10
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_38 :
    m9t10_04bbaa_odBoxOk 10
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_39 :
    m9t10_04bbaa_odBoxOk 10
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_40 :
    m9t10_04bbaa_odBoxOk 10
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_41 :
    m9t10_04bbaa_odBoxOk 10
      ⟨237, 245, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_42 :
    m9t10_04bbaa_odBoxOk 10
      ⟨245, 253, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_43 :
    m9t10_04bbaa_odBoxOk 10
      ⟨253, 261, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_44 :
    m9t10_04bbaa_odBoxOk 10
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_45 :
    m9t10_04bbaa_odBoxOk 10
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_46 :
    m9t10_04bbaa_odBoxOk 10
      ⟨277, 293, 8, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_47 :
    m9t10_04bbaa_odBoxOk 10
      ⟨293, 309, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_48 :
    m9t10_04bbaa_odBoxOk 10
      ⟨309, 325, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_49 :
    m9t10_04bbaa_odBoxOk 10
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_50 :
    m9t10_04bbaa_odBoxOk 10
      ⟨341, 357, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_51 :
    m9t10_04bbaa_odBoxOk 10
      ⟨714, 741, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_04bbaa_od10_52 :
    m9t10_04bbaa_odBoxOk 10
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t10_04bbaa_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_04bbaa_pPos m9t10_04bbaa_pNeg m9t10_04bbaa_pPosCol m9t10_04bbaa_pNegCol
      4134 4135 11216 11218 8000 10
      48 1 11 1 m9t10_04bbaa_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_04bbaa_od10_52 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
