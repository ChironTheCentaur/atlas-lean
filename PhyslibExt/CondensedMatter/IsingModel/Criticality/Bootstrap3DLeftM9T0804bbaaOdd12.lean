/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Odd Chunk 12 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..19]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od15_0 :
    m9t08_04bbaa_odBoxOk 15
      ⟨64, 65, 4, 44, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_1 :
    m9t08_04bbaa_odBoxOk 15
      ⟨130, 131, 8, 44, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_2 :
    m9t08_04bbaa_odBoxOk 15
      ⟨131, 132, 8, 44, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_3 :
    m9t08_04bbaa_odBoxOk 15
      ⟨132, 133, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_4 :
    m9t08_04bbaa_odBoxOk 15
      ⟨133, 134, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_5 :
    m9t08_04bbaa_odBoxOk 15
      ⟨134, 135, 8, 44, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_6 :
    m9t08_04bbaa_odBoxOk 15
      ⟨135, 137, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_7 :
    m9t08_04bbaa_odBoxOk 15
      ⟨137, 139, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_8 :
    m9t08_04bbaa_odBoxOk 15
      ⟨139, 141, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_9 :
    m9t08_04bbaa_odBoxOk 15
      ⟨141, 143, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_10 :
    m9t08_04bbaa_odBoxOk 15
      ⟨143, 145, 8, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_11 :
    m9t08_04bbaa_odBoxOk 15
      ⟨145, 149, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_12 :
    m9t08_04bbaa_odBoxOk 15
      ⟨149, 153, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_13 :
    m9t08_04bbaa_odBoxOk 15
      ⟨153, 157, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_14 :
    m9t08_04bbaa_odBoxOk 15
      ⟨157, 161, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_15 :
    m9t08_04bbaa_odBoxOk 15
      ⟨161, 165, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_16 :
    m9t08_04bbaa_odBoxOk 15
      ⟨165, 169, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_17 :
    m9t08_04bbaa_odBoxOk 15
      ⟨169, 173, 8, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_18 :
    m9t08_04bbaa_odBoxOk 15
      ⟨173, 177, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_19 :
    m9t08_04bbaa_odBoxOk 15
      ⟨177, 181, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_20 :
    m9t08_04bbaa_odBoxOk 15
      ⟨181, 185, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_21 :
    m9t08_04bbaa_odBoxOk 15
      ⟨185, 193, 8, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_22 :
    m9t08_04bbaa_odBoxOk 15
      ⟨193, 201, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_23 :
    m9t08_04bbaa_odBoxOk 15
      ⟨201, 209, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_24 :
    m9t08_04bbaa_odBoxOk 15
      ⟨209, 217, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_25 :
    m9t08_04bbaa_odBoxOk 15
      ⟨217, 225, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_26 :
    m9t08_04bbaa_odBoxOk 15
      ⟨225, 233, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_27 :
    m9t08_04bbaa_odBoxOk 15
      ⟨233, 241, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_28 :
    m9t08_04bbaa_odBoxOk 15
      ⟨241, 249, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_29 :
    m9t08_04bbaa_odBoxOk 15
      ⟨249, 257, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_30 :
    m9t08_04bbaa_odBoxOk 15
      ⟨257, 265, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_31 :
    m9t08_04bbaa_odBoxOk 15
      ⟨265, 273, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_32 :
    m9t08_04bbaa_odBoxOk 15
      ⟨273, 281, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_33 :
    m9t08_04bbaa_odBoxOk 15
      ⟨281, 289, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_34 :
    m9t08_04bbaa_odBoxOk 15
      ⟨289, 297, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_35 :
    m9t08_04bbaa_odBoxOk 15
      ⟨297, 305, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_36 :
    m9t08_04bbaa_odBoxOk 15
      ⟨305, 313, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_37 :
    m9t08_04bbaa_odBoxOk 15
      ⟨313, 321, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_38 :
    m9t08_04bbaa_odBoxOk 15
      ⟨321, 329, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_39 :
    m9t08_04bbaa_odBoxOk 15
      ⟨329, 345, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_40 :
    m9t08_04bbaa_odBoxOk 15
      ⟨345, 361, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_41 :
    m9t08_04bbaa_odBoxOk 15
      ⟨361, 377, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_42 :
    m9t08_04bbaa_odBoxOk 15
      ⟨377, 393, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_43 :
    m9t08_04bbaa_odBoxOk 15
      ⟨393, 409, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_44 :
    m9t08_04bbaa_odBoxOk 15
      ⟨409, 425, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_45 :
    m9t08_04bbaa_odBoxOk 15
      ⟨425, 441, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_46 :
    m9t08_04bbaa_odBoxOk 15
      ⟨441, 457, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od15_47 :
    m9t08_04bbaa_odBoxOk 15
      ⟨457, 480, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 15
      60 1 16 1 m9t08_04bbaa_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od15_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od16_0 :
    m9t08_04bbaa_odBoxOk 16
      ⟨68, 69, 4, 43, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_1 :
    m9t08_04bbaa_odBoxOk 16
      ⟨69, 70, 4, 43, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_2 :
    m9t08_04bbaa_odBoxOk 16
      ⟨70, 71, 4, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_3 :
    m9t08_04bbaa_odBoxOk 16
      ⟨71, 72, 4, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_4 :
    m9t08_04bbaa_odBoxOk 16
      ⟨72, 73, 4, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_5 :
    m9t08_04bbaa_odBoxOk 16
      ⟨73, 74, 4, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_6 :
    m9t08_04bbaa_odBoxOk 16
      ⟨74, 75, 4, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_7 :
    m9t08_04bbaa_odBoxOk 16
      ⟨75, 76, 4, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_8 :
    m9t08_04bbaa_odBoxOk 16
      ⟨76, 77, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_9 :
    m9t08_04bbaa_odBoxOk 16
      ⟨77, 78, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_10 :
    m9t08_04bbaa_odBoxOk 16
      ⟨78, 79, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_11 :
    m9t08_04bbaa_odBoxOk 16
      ⟨79, 80, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_12 :
    m9t08_04bbaa_odBoxOk 16
      ⟨80, 81, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_13 :
    m9t08_04bbaa_odBoxOk 16
      ⟨81, 82, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_14 :
    m9t08_04bbaa_odBoxOk 16
      ⟨82, 83, 4, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_15 :
    m9t08_04bbaa_odBoxOk 16
      ⟨83, 85, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_16 :
    m9t08_04bbaa_odBoxOk 16
      ⟨85, 87, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_17 :
    m9t08_04bbaa_odBoxOk 16
      ⟨87, 89, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_18 :
    m9t08_04bbaa_odBoxOk 16
      ⟨89, 91, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_19 :
    m9t08_04bbaa_odBoxOk 16
      ⟨91, 93, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_20 :
    m9t08_04bbaa_odBoxOk 16
      ⟨93, 95, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_21 :
    m9t08_04bbaa_odBoxOk 16
      ⟨95, 97, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_22 :
    m9t08_04bbaa_odBoxOk 16
      ⟨97, 99, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_23 :
    m9t08_04bbaa_odBoxOk 16
      ⟨99, 101, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_24 :
    m9t08_04bbaa_odBoxOk 16
      ⟨101, 103, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_25 :
    m9t08_04bbaa_odBoxOk 16
      ⟨103, 105, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_26 :
    m9t08_04bbaa_odBoxOk 16
      ⟨105, 107, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_27 :
    m9t08_04bbaa_odBoxOk 16
      ⟨107, 109, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_28 :
    m9t08_04bbaa_odBoxOk 16
      ⟨109, 113, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_29 :
    m9t08_04bbaa_odBoxOk 16
      ⟨113, 117, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_30 :
    m9t08_04bbaa_odBoxOk 16
      ⟨117, 121, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_31 :
    m9t08_04bbaa_odBoxOk 16
      ⟨121, 125, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_32 :
    m9t08_04bbaa_odBoxOk 16
      ⟨125, 129, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_33 :
    m9t08_04bbaa_odBoxOk 16
      ⟨129, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_34 :
    m9t08_04bbaa_odBoxOk 16
      ⟨133, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_35 :
    m9t08_04bbaa_odBoxOk 16
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_36 :
    m9t08_04bbaa_odBoxOk 16
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_37 :
    m9t08_04bbaa_odBoxOk 16
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_38 :
    m9t08_04bbaa_odBoxOk 16
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_39 :
    m9t08_04bbaa_odBoxOk 16
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_40 :
    m9t08_04bbaa_odBoxOk 16
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_41 :
    m9t08_04bbaa_odBoxOk 16
      ⟨161, 165, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_42 :
    m9t08_04bbaa_odBoxOk 16
      ⟨165, 169, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_43 :
    m9t08_04bbaa_odBoxOk 16
      ⟨169, 177, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_44 :
    m9t08_04bbaa_odBoxOk 16
      ⟨177, 185, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_45 :
    m9t08_04bbaa_odBoxOk 16
      ⟨185, 193, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_46 :
    m9t08_04bbaa_odBoxOk 16
      ⟨193, 201, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_47 :
    m9t08_04bbaa_odBoxOk 16
      ⟨201, 209, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_48 :
    m9t08_04bbaa_odBoxOk 16
      ⟨209, 217, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_49 :
    m9t08_04bbaa_odBoxOk 16
      ⟨217, 225, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_50 :
    m9t08_04bbaa_odBoxOk 16
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od16_51 :
    m9t08_04bbaa_odBoxOk 16
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 16
      60 1 17 1 m9t08_04bbaa_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od16_51 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od17_0 :
    m9t08_04bbaa_odBoxOk 17
      ⟨72, 73, 4, 42, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_1 :
    m9t08_04bbaa_odBoxOk 17
      ⟨73, 74, 4, 42, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_2 :
    m9t08_04bbaa_odBoxOk 17
      ⟨74, 75, 4, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_3 :
    m9t08_04bbaa_odBoxOk 17
      ⟨75, 76, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_4 :
    m9t08_04bbaa_odBoxOk 17
      ⟨76, 77, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_5 :
    m9t08_04bbaa_odBoxOk 17
      ⟨77, 78, 4, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_6 :
    m9t08_04bbaa_odBoxOk 17
      ⟨78, 79, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_7 :
    m9t08_04bbaa_odBoxOk 17
      ⟨79, 80, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_8 :
    m9t08_04bbaa_odBoxOk 17
      ⟨40, 41, 2, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_9 :
    m9t08_04bbaa_odBoxOk 17
      ⟨41, 42, 2, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_10 :
    m9t08_04bbaa_odBoxOk 17
      ⟨42, 43, 2, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_11 :
    m9t08_04bbaa_odBoxOk 17
      ⟨43, 44, 2, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_12 :
    m9t08_04bbaa_odBoxOk 17
      ⟨44, 45, 2, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_13 :
    m9t08_04bbaa_odBoxOk 17
      ⟨45, 46, 2, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_14 :
    m9t08_04bbaa_odBoxOk 17
      ⟨46, 47, 2, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_15 :
    m9t08_04bbaa_odBoxOk 17
      ⟨47, 48, 2, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_16 :
    m9t08_04bbaa_odBoxOk 17
      ⟨24, 25, 1, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_17 :
    m9t08_04bbaa_odBoxOk 17
      ⟨25, 26, 1, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_18 :
    m9t08_04bbaa_odBoxOk 17
      ⟨26, 27, 1, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_19 :
    m9t08_04bbaa_odBoxOk 17
      ⟨27, 28, 1, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_20 :
    m9t08_04bbaa_odBoxOk 17
      ⟨28, 29, 1, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_21 :
    m9t08_04bbaa_odBoxOk 17
      ⟨29, 30, 1, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_22 :
    m9t08_04bbaa_odBoxOk 17
      ⟨30, 31, 1, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_23 :
    m9t08_04bbaa_odBoxOk 17
      ⟨31, 32, 1, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_24 :
    m9t08_04bbaa_odBoxOk 17
      ⟨32, 33, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_25 :
    m9t08_04bbaa_odBoxOk 17
      ⟨33, 34, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_26 :
    m9t08_04bbaa_odBoxOk 17
      ⟨34, 35, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_27 :
    m9t08_04bbaa_odBoxOk 17
      ⟨35, 36, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_28 :
    m9t08_04bbaa_odBoxOk 17
      ⟨36, 37, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_29 :
    m9t08_04bbaa_odBoxOk 17
      ⟨37, 38, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_30 :
    m9t08_04bbaa_odBoxOk 17
      ⟨38, 39, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_31 :
    m9t08_04bbaa_odBoxOk 17
      ⟨39, 40, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_32 :
    m9t08_04bbaa_odBoxOk 17
      ⟨40, 41, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_33 :
    m9t08_04bbaa_odBoxOk 17
      ⟨41, 43, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_34 :
    m9t08_04bbaa_odBoxOk 17
      ⟨43, 45, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_35 :
    m9t08_04bbaa_odBoxOk 17
      ⟨45, 47, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_36 :
    m9t08_04bbaa_odBoxOk 17
      ⟨47, 49, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_37 :
    m9t08_04bbaa_odBoxOk 17
      ⟨49, 51, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_38 :
    m9t08_04bbaa_odBoxOk 17
      ⟨51, 53, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_39 :
    m9t08_04bbaa_odBoxOk 17
      ⟨53, 55, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_40 :
    m9t08_04bbaa_odBoxOk 17
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od17_41 :
    m9t08_04bbaa_odBoxOk 17
      ⟨57, 60, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 17
      60 1 18 1 m9t08_04bbaa_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od17_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od18_0 :
    m9t08_04bbaa_odBoxOk 18
      ⟨76, 77, 4, 41, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_1 :
    m9t08_04bbaa_odBoxOk 18
      ⟨77, 78, 4, 41, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_2 :
    m9t08_04bbaa_odBoxOk 18
      ⟨78, 79, 4, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_3 :
    m9t08_04bbaa_odBoxOk 18
      ⟨79, 80, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_4 :
    m9t08_04bbaa_odBoxOk 18
      ⟨80, 81, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_5 :
    m9t08_04bbaa_odBoxOk 18
      ⟨81, 82, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_6 :
    m9t08_04bbaa_odBoxOk 18
      ⟨82, 83, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_7 :
    m9t08_04bbaa_odBoxOk 18
      ⟨83, 84, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_8 :
    m9t08_04bbaa_odBoxOk 18
      ⟨84, 85, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_9 :
    m9t08_04bbaa_odBoxOk 18
      ⟨85, 86, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_10 :
    m9t08_04bbaa_odBoxOk 18
      ⟨86, 87, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_11 :
    m9t08_04bbaa_odBoxOk 18
      ⟨87, 88, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_12 :
    m9t08_04bbaa_odBoxOk 18
      ⟨44, 45, 2, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_13 :
    m9t08_04bbaa_odBoxOk 18
      ⟨45, 46, 2, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_14 :
    m9t08_04bbaa_odBoxOk 18
      ⟨46, 47, 2, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_15 :
    m9t08_04bbaa_odBoxOk 18
      ⟨47, 48, 2, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_16 :
    m9t08_04bbaa_odBoxOk 18
      ⟨48, 49, 2, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_17 :
    m9t08_04bbaa_odBoxOk 18
      ⟨49, 50, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_18 :
    m9t08_04bbaa_odBoxOk 18
      ⟨50, 51, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_19 :
    m9t08_04bbaa_odBoxOk 18
      ⟨51, 52, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_20 :
    m9t08_04bbaa_odBoxOk 18
      ⟨52, 53, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_21 :
    m9t08_04bbaa_odBoxOk 18
      ⟨53, 54, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_22 :
    m9t08_04bbaa_odBoxOk 18
      ⟨54, 55, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_23 :
    m9t08_04bbaa_odBoxOk 18
      ⟨55, 56, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_24 :
    m9t08_04bbaa_odBoxOk 18
      ⟨28, 29, 1, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_25 :
    m9t08_04bbaa_odBoxOk 18
      ⟨29, 30, 1, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_26 :
    m9t08_04bbaa_odBoxOk 18
      ⟨30, 31, 1, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_27 :
    m9t08_04bbaa_odBoxOk 18
      ⟨31, 32, 1, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_28 :
    m9t08_04bbaa_odBoxOk 18
      ⟨32, 33, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_29 :
    m9t08_04bbaa_odBoxOk 18
      ⟨33, 34, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_30 :
    m9t08_04bbaa_odBoxOk 18
      ⟨34, 35, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_31 :
    m9t08_04bbaa_odBoxOk 18
      ⟨35, 36, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_32 :
    m9t08_04bbaa_odBoxOk 18
      ⟨36, 37, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_33 :
    m9t08_04bbaa_odBoxOk 18
      ⟨37, 38, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_34 :
    m9t08_04bbaa_odBoxOk 18
      ⟨38, 39, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_35 :
    m9t08_04bbaa_odBoxOk 18
      ⟨39, 40, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_36 :
    m9t08_04bbaa_odBoxOk 18
      ⟨40, 41, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_37 :
    m9t08_04bbaa_odBoxOk 18
      ⟨41, 42, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_38 :
    m9t08_04bbaa_odBoxOk 18
      ⟨42, 43, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_39 :
    m9t08_04bbaa_odBoxOk 18
      ⟨43, 45, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_40 :
    m9t08_04bbaa_odBoxOk 18
      ⟨45, 47, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_41 :
    m9t08_04bbaa_odBoxOk 18
      ⟨47, 49, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_42 :
    m9t08_04bbaa_odBoxOk 18
      ⟨49, 51, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_43 :
    m9t08_04bbaa_odBoxOk 18
      ⟨51, 53, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_44 :
    m9t08_04bbaa_odBoxOk 18
      ⟨53, 55, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_45 :
    m9t08_04bbaa_odBoxOk 18
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_46 :
    m9t08_04bbaa_odBoxOk 18
      ⟨114, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od18_47 :
    m9t08_04bbaa_odBoxOk 18
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 18
      60 1 19 1 m9t08_04bbaa_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od18_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od19_0 :
    m9t08_04bbaa_odBoxOk 19
      ⟨80, 81, 4, 40, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_1 :
    m9t08_04bbaa_odBoxOk 19
      ⟨81, 82, 4, 40, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_2 :
    m9t08_04bbaa_odBoxOk 19
      ⟨82, 83, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_3 :
    m9t08_04bbaa_odBoxOk 19
      ⟨83, 84, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_4 :
    m9t08_04bbaa_odBoxOk 19
      ⟨84, 85, 4, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_5 :
    m9t08_04bbaa_odBoxOk 19
      ⟨85, 86, 4, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_6 :
    m9t08_04bbaa_odBoxOk 19
      ⟨86, 87, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_7 :
    m9t08_04bbaa_odBoxOk 19
      ⟨87, 89, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_8 :
    m9t08_04bbaa_odBoxOk 19
      ⟨89, 91, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_9 :
    m9t08_04bbaa_odBoxOk 19
      ⟨91, 93, 4, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_10 :
    m9t08_04bbaa_odBoxOk 19
      ⟨93, 95, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_11 :
    m9t08_04bbaa_odBoxOk 19
      ⟨95, 97, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_12 :
    m9t08_04bbaa_odBoxOk 19
      ⟨97, 99, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_13 :
    m9t08_04bbaa_odBoxOk 19
      ⟨99, 101, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_14 :
    m9t08_04bbaa_odBoxOk 19
      ⟨101, 105, 4, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_15 :
    m9t08_04bbaa_odBoxOk 19
      ⟨105, 109, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_16 :
    m9t08_04bbaa_odBoxOk 19
      ⟨109, 113, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_17 :
    m9t08_04bbaa_odBoxOk 19
      ⟨113, 117, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_18 :
    m9t08_04bbaa_odBoxOk 19
      ⟨117, 121, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_19 :
    m9t08_04bbaa_odBoxOk 19
      ⟨121, 125, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_20 :
    m9t08_04bbaa_odBoxOk 19
      ⟨125, 129, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_21 :
    m9t08_04bbaa_odBoxOk 19
      ⟨129, 133, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_22 :
    m9t08_04bbaa_odBoxOk 19
      ⟨133, 137, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_23 :
    m9t08_04bbaa_odBoxOk 19
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_24 :
    m9t08_04bbaa_odBoxOk 19
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_25 :
    m9t08_04bbaa_odBoxOk 19
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_26 :
    m9t08_04bbaa_odBoxOk 19
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_27 :
    m9t08_04bbaa_odBoxOk 19
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_28 :
    m9t08_04bbaa_odBoxOk 19
      ⟨157, 161, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_29 :
    m9t08_04bbaa_odBoxOk 19
      ⟨161, 165, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_30 :
    m9t08_04bbaa_odBoxOk 19
      ⟨165, 169, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_31 :
    m9t08_04bbaa_odBoxOk 19
      ⟨169, 177, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_32 :
    m9t08_04bbaa_odBoxOk 19
      ⟨177, 185, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_33 :
    m9t08_04bbaa_odBoxOk 19
      ⟨185, 193, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_34 :
    m9t08_04bbaa_odBoxOk 19
      ⟨193, 201, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_35 :
    m9t08_04bbaa_odBoxOk 19
      ⟨201, 209, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_36 :
    m9t08_04bbaa_odBoxOk 19
      ⟨209, 217, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_37 :
    m9t08_04bbaa_odBoxOk 19
      ⟨217, 225, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_38 :
    m9t08_04bbaa_odBoxOk 19
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od19_39 :
    m9t08_04bbaa_odBoxOk 19
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 19
      60 1 20 1 m9t08_04bbaa_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od19_39 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
