/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbaCore

/-!
# Mixed Odd Chunk 9 for `[0.51805,0.5184]x[1.382792,1.383146]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b5art5_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bba_od9_0 :
    b5art5_00bba_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_1 :
    b5art5_00bba_odBoxOk 9
      ⟨161, 162, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_2 :
    b5art5_00bba_odBoxOk 9
      ⟨324, 325, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_3 :
    b5art5_00bba_odBoxOk 9
      ⟨325, 326, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_4 :
    b5art5_00bba_odBoxOk 9
      ⟨326, 327, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_5 :
    b5art5_00bba_odBoxOk 9
      ⟨327, 328, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_6 :
    b5art5_00bba_odBoxOk 9
      ⟨328, 329, 32, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_7 :
    b5art5_00bba_odBoxOk 9
      ⟨329, 330, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_8 :
    b5art5_00bba_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_9 :
    b5art5_00bba_odBoxOk 9
      ⟨331, 332, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_10 :
    b5art5_00bba_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_11 :
    b5art5_00bba_odBoxOk 9
      ⟨333, 335, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_12 :
    b5art5_00bba_odBoxOk 9
      ⟨335, 337, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_13 :
    b5art5_00bba_odBoxOk 9
      ⟨337, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_14 :
    b5art5_00bba_odBoxOk 9
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_15 :
    b5art5_00bba_odBoxOk 9
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_16 :
    b5art5_00bba_odBoxOk 9
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_17 :
    b5art5_00bba_odBoxOk 9
      ⟨345, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_18 :
    b5art5_00bba_odBoxOk 9
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_19 :
    b5art5_00bba_odBoxOk 9
      ⟨353, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_20 :
    b5art5_00bba_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_21 :
    b5art5_00bba_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_22 :
    b5art5_00bba_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_23 :
    b5art5_00bba_odBoxOk 9
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_24 :
    b5art5_00bba_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_25 :
    b5art5_00bba_odBoxOk 9
      ⟨377, 385, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_26 :
    b5art5_00bba_odBoxOk 9
      ⟨385, 393, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_27 :
    b5art5_00bba_odBoxOk 9
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_28 :
    b5art5_00bba_odBoxOk 9
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_29 :
    b5art5_00bba_odBoxOk 9
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_30 :
    b5art5_00bba_odBoxOk 9
      ⟨417, 425, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_31 :
    b5art5_00bba_odBoxOk 9
      ⟨425, 433, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_32 :
    b5art5_00bba_odBoxOk 9
      ⟨433, 441, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_33 :
    b5art5_00bba_odBoxOk 9
      ⟨441, 449, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_34 :
    b5art5_00bba_odBoxOk 9
      ⟨449, 457, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_35 :
    b5art5_00bba_odBoxOk 9
      ⟨457, 473, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_36 :
    b5art5_00bba_odBoxOk 9
      ⟨473, 489, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_37 :
    b5art5_00bba_odBoxOk 9
      ⟨489, 505, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_38 :
    b5art5_00bba_odBoxOk 9
      ⟨505, 521, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_39 :
    b5art5_00bba_odBoxOk 9
      ⟨521, 537, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_40 :
    b5art5_00bba_odBoxOk 9
      ⟨537, 553, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_41 :
    b5art5_00bba_odBoxOk 9
      ⟨553, 569, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_42 :
    b5art5_00bba_odBoxOk 9
      ⟨569, 585, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_43 :
    b5art5_00bba_odBoxOk 9
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_44 :
    b5art5_00bba_odBoxOk 9
      ⟨601, 633, 32, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_45 :
    b5art5_00bba_odBoxOk 9
      ⟨633, 665, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_46 :
    b5art5_00bba_odBoxOk 9
      ⟨665, 697, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_47 :
    b5art5_00bba_odBoxOk 9
      ⟨697, 729, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_48 :
    b5art5_00bba_odBoxOk 9
      ⟨729, 761, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_49 :
    b5art5_00bba_odBoxOk 9
      ⟨761, 793, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_50 :
    b5art5_00bba_odBoxOk 9
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_51 :
    b5art5_00bba_odBoxOk 9
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_52 :
    b5art5_00bba_odBoxOk 9
      ⟨857, 921, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_53 :
    b5art5_00bba_odBoxOk 9
      ⟨921, 985, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_54 :
    b5art5_00bba_odBoxOk 9
      ⟨985, 1049, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_55 :
    b5art5_00bba_odBoxOk 9
      ⟨1049, 1113, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_56 :
    b5art5_00bba_odBoxOk 9
      ⟨1113, 1177, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_57 :
    b5art5_00bba_odBoxOk 9
      ⟨1177, 1241, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_58 :
    b5art5_00bba_odBoxOk 9
      ⟨1241, 1305, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_59 :
    b5art5_00bba_odBoxOk 9
      ⟨1305, 1433, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od9_60 :
    b5art5_00bba_odBoxOk 9
      ⟨1433, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b5art5_00bba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 9
      48 1 10 1 b5art5_00bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od9_60 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
