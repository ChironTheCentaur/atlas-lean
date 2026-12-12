/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo18Core

/-!
# Mixed Odd Chunk 2 for `[0.507,0.508]x[1.18,1.1875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..4]` for `m4lo_18` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_18_od3_0 :
    m4lo_18_odBoxOk 3
      ⟨64, 65, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_1 :
    m4lo_18_odBoxOk 3
      ⟨65, 66, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_2 :
    m4lo_18_odBoxOk 3
      ⟨66, 67, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_3 :
    m4lo_18_odBoxOk 3
      ⟨67, 68, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_4 :
    m4lo_18_odBoxOk 3
      ⟨68, 69, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_5 :
    m4lo_18_odBoxOk 3
      ⟨69, 70, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_6 :
    m4lo_18_odBoxOk 3
      ⟨70, 71, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_7 :
    m4lo_18_odBoxOk 3
      ⟨71, 72, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_8 :
    m4lo_18_odBoxOk 3
      ⟨144, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_9 :
    m4lo_18_odBoxOk 3
      ⟨145, 146, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_10 :
    m4lo_18_odBoxOk 3
      ⟨146, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_11 :
    m4lo_18_odBoxOk 3
      ⟨147, 149, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_12 :
    m4lo_18_odBoxOk 3
      ⟨149, 151, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_13 :
    m4lo_18_odBoxOk 3
      ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_14 :
    m4lo_18_odBoxOk 3
      ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_15 :
    m4lo_18_odBoxOk 3
      ⟨155, 157, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_16 :
    m4lo_18_odBoxOk 3
      ⟨157, 159, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_17 :
    m4lo_18_odBoxOk 3
      ⟨159, 161, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_18 :
    m4lo_18_odBoxOk 3
      ⟨161, 165, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_19 :
    m4lo_18_odBoxOk 3
      ⟨165, 169, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_20 :
    m4lo_18_odBoxOk 3
      ⟨169, 173, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_21 :
    m4lo_18_odBoxOk 3
      ⟨173, 177, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_22 :
    m4lo_18_odBoxOk 3
      ⟨177, 181, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_23 :
    m4lo_18_odBoxOk 3
      ⟨181, 185, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_24 :
    m4lo_18_odBoxOk 3
      ⟨185, 193, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_25 :
    m4lo_18_odBoxOk 3
      ⟨193, 201, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_26 :
    m4lo_18_odBoxOk 3
      ⟨201, 209, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_27 :
    m4lo_18_odBoxOk 3
      ⟨209, 217, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_28 :
    m4lo_18_odBoxOk 3
      ⟨217, 225, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_29 :
    m4lo_18_odBoxOk 3
      ⟨225, 233, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_30 :
    m4lo_18_odBoxOk 3
      ⟨233, 249, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_31 :
    m4lo_18_odBoxOk 3
      ⟨249, 265, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_32 :
    m4lo_18_odBoxOk 3
      ⟨265, 281, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_33 :
    m4lo_18_odBoxOk 3
      ⟨281, 297, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_34 :
    m4lo_18_odBoxOk 3
      ⟨297, 313, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_35 :
    m4lo_18_odBoxOk 3
      ⟨313, 345, 32, 31, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_36 :
    m4lo_18_odBoxOk 3
      ⟨345, 377, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_37 :
    m4lo_18_odBoxOk 3
      ⟨377, 409, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_38 :
    m4lo_18_odBoxOk 3
      ⟨409, 441, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_39 :
    m4lo_18_odBoxOk 3
      ⟨441, 473, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_40 :
    m4lo_18_odBoxOk 3
      ⟨473, 537, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_41 :
    m4lo_18_odBoxOk 3
      ⟨537, 601, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_42 :
    m4lo_18_odBoxOk 3
      ⟨601, 665, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_43 :
    m4lo_18_odBoxOk 3
      ⟨665, 729, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_44 :
    m4lo_18_odBoxOk 3
      ⟨729, 793, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_45 :
    m4lo_18_odBoxOk 3
      ⟨793, 857, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_46 :
    m4lo_18_odBoxOk 3
      ⟨857, 985, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_47 :
    m4lo_18_odBoxOk 3
      ⟨985, 1113, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_48 :
    m4lo_18_odBoxOk 3
      ⟨1113, 1241, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od3_49 :
    m4lo_18_odBoxOk 3
      ⟨1241, 1280, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_18_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_18_pPos m4lo_18_pNeg m4lo_18_pPosCol m4lo_18_pNegCol
      1014 1016 2360 2375 2000 3
      40 1 4 1 m4lo_18_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od3_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4lo_18_od4_0 :
    m4lo_18_odBoxOk 4
      ⟨20, 21, 4, 35, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_1 :
    m4lo_18_odBoxOk 4
      ⟨42, 43, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_2 :
    m4lo_18_odBoxOk 4
      ⟨43, 44, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_3 :
    m4lo_18_odBoxOk 4
      ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_4 :
    m4lo_18_odBoxOk 4
      ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_5 :
    m4lo_18_odBoxOk 4
      ⟨46, 47, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_6 :
    m4lo_18_odBoxOk 4
      ⟨47, 48, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_7 :
    m4lo_18_odBoxOk 4
      ⟨48, 49, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_8 :
    m4lo_18_odBoxOk 4
      ⟨49, 50, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_9 :
    m4lo_18_odBoxOk 4
      ⟨50, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_10 :
    m4lo_18_odBoxOk 4
      ⟨51, 52, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_11 :
    m4lo_18_odBoxOk 4
      ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_12 :
    m4lo_18_odBoxOk 4
      ⟨53, 55, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_13 :
    m4lo_18_odBoxOk 4
      ⟨55, 57, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_14 :
    m4lo_18_odBoxOk 4
      ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_15 :
    m4lo_18_odBoxOk 4
      ⟨59, 61, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_16 :
    m4lo_18_odBoxOk 4
      ⟨61, 63, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_17 :
    m4lo_18_odBoxOk 4
      ⟨63, 65, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_18 :
    m4lo_18_odBoxOk 4
      ⟨65, 69, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_19 :
    m4lo_18_odBoxOk 4
      ⟨69, 73, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_20 :
    m4lo_18_odBoxOk 4
      ⟨73, 77, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_21 :
    m4lo_18_odBoxOk 4
      ⟨77, 81, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_22 :
    m4lo_18_odBoxOk 4
      ⟨81, 85, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_23 :
    m4lo_18_odBoxOk 4
      ⟨85, 89, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_24 :
    m4lo_18_odBoxOk 4
      ⟨89, 93, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_25 :
    m4lo_18_odBoxOk 4
      ⟨93, 97, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_26 :
    m4lo_18_odBoxOk 4
      ⟨97, 105, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_27 :
    m4lo_18_odBoxOk 4
      ⟨105, 113, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_28 :
    m4lo_18_odBoxOk 4
      ⟨113, 121, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_29 :
    m4lo_18_odBoxOk 4
      ⟨121, 129, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_30 :
    m4lo_18_odBoxOk 4
      ⟨129, 137, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_31 :
    m4lo_18_odBoxOk 4
      ⟨137, 145, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_32 :
    m4lo_18_odBoxOk 4
      ⟨145, 153, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_33 :
    m4lo_18_odBoxOk 4
      ⟨153, 161, 8, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_34 :
    m4lo_18_odBoxOk 4
      ⟨161, 169, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_35 :
    m4lo_18_odBoxOk 4
      ⟨169, 185, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_36 :
    m4lo_18_odBoxOk 4
      ⟨185, 201, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_37 :
    m4lo_18_odBoxOk 4
      ⟨201, 217, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_38 :
    m4lo_18_odBoxOk 4
      ⟨217, 233, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_39 :
    m4lo_18_odBoxOk 4
      ⟨233, 249, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_40 :
    m4lo_18_odBoxOk 4
      ⟨249, 265, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_41 :
    m4lo_18_odBoxOk 4
      ⟨265, 281, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_42 :
    m4lo_18_odBoxOk 4
      ⟨281, 297, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_18_od4_43 :
    m4lo_18_odBoxOk 4
      ⟨297, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_18_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_18_pPos m4lo_18_pNeg m4lo_18_pPosCol m4lo_18_pNegCol
      1014 1016 2360 2375 2000 4
      40 1 5 1 m4lo_18_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_18_od4_43 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
