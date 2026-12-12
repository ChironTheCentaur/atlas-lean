/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17babaaCore

/-!
# Mixed Odd Chunk 7 for `[0.512,0.512375]x[1.28875,1.289375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7a_17babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babaa_od7_0 :
    m7a_17babaa_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_1 :
    m7a_17babaa_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_2 :
    m7a_17babaa_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_3 :
    m7a_17babaa_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_4 :
    m7a_17babaa_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_5 :
    m7a_17babaa_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_6 :
    m7a_17babaa_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_7 :
    m7a_17babaa_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_8 :
    m7a_17babaa_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_9 :
    m7a_17babaa_odBoxOk 7
      ⟨138, 139, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_10 :
    m7a_17babaa_odBoxOk 7
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_11 :
    m7a_17babaa_odBoxOk 7
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_12 :
    m7a_17babaa_odBoxOk 7
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_13 :
    m7a_17babaa_odBoxOk 7
      ⟨142, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_14 :
    m7a_17babaa_odBoxOk 7
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_15 :
    m7a_17babaa_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_16 :
    m7a_17babaa_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_17 :
    m7a_17babaa_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_18 :
    m7a_17babaa_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_19 :
    m7a_17babaa_odBoxOk 7
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_20 :
    m7a_17babaa_odBoxOk 7
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_21 :
    m7a_17babaa_odBoxOk 7
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_22 :
    m7a_17babaa_odBoxOk 7
      ⟨151, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_23 :
    m7a_17babaa_odBoxOk 7
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_24 :
    m7a_17babaa_odBoxOk 7
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_25 :
    m7a_17babaa_odBoxOk 7
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_26 :
    m7a_17babaa_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_27 :
    m7a_17babaa_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_28 :
    m7a_17babaa_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_29 :
    m7a_17babaa_odBoxOk 7
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_30 :
    m7a_17babaa_odBoxOk 7
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_31 :
    m7a_17babaa_odBoxOk 7
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_32 :
    m7a_17babaa_odBoxOk 7
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_33 :
    m7a_17babaa_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_34 :
    m7a_17babaa_odBoxOk 7
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_35 :
    m7a_17babaa_odBoxOk 7
      ⟨177, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_36 :
    m7a_17babaa_odBoxOk 7
      ⟨181, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_37 :
    m7a_17babaa_odBoxOk 7
      ⟨185, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_38 :
    m7a_17babaa_odBoxOk 7
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_39 :
    m7a_17babaa_odBoxOk 7
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_40 :
    m7a_17babaa_odBoxOk 7
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_41 :
    m7a_17babaa_odBoxOk 7
      ⟨201, 205, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_42 :
    m7a_17babaa_odBoxOk 7
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_43 :
    m7a_17babaa_odBoxOk 7
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_44 :
    m7a_17babaa_odBoxOk 7
      ⟨213, 217, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_45 :
    m7a_17babaa_odBoxOk 7
      ⟨217, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_46 :
    m7a_17babaa_odBoxOk 7
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_47 :
    m7a_17babaa_odBoxOk 7
      ⟨225, 233, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_48 :
    m7a_17babaa_odBoxOk 7
      ⟨233, 241, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_49 :
    m7a_17babaa_odBoxOk 7
      ⟨241, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_50 :
    m7a_17babaa_odBoxOk 7
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_51 :
    m7a_17babaa_odBoxOk 7
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_52 :
    m7a_17babaa_odBoxOk 7
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_53 :
    m7a_17babaa_odBoxOk 7
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_54 :
    m7a_17babaa_odBoxOk 7
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_55 :
    m7a_17babaa_odBoxOk 7
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_56 :
    m7a_17babaa_odBoxOk 7
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_57 :
    m7a_17babaa_odBoxOk 7
      ⟨305, 313, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_58 :
    m7a_17babaa_odBoxOk 7
      ⟨313, 321, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_59 :
    m7a_17babaa_odBoxOk 7
      ⟨321, 337, 16, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_60 :
    m7a_17babaa_odBoxOk 7
      ⟨337, 353, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_61 :
    m7a_17babaa_odBoxOk 7
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_62 :
    m7a_17babaa_odBoxOk 7
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_63 :
    m7a_17babaa_odBoxOk 7
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_64 :
    m7a_17babaa_odBoxOk 7
      ⟨401, 417, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_65 :
    m7a_17babaa_odBoxOk 7
      ⟨417, 433, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_66 :
    m7a_17babaa_odBoxOk 7
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_67 :
    m7a_17babaa_odBoxOk 7
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_68 :
    m7a_17babaa_odBoxOk 7
      ⟨465, 481, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_69 :
    m7a_17babaa_odBoxOk 7
      ⟨481, 497, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_70 :
    m7a_17babaa_odBoxOk 7
      ⟨497, 513, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_71 :
    m7a_17babaa_odBoxOk 7
      ⟨513, 545, 16, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_72 :
    m7a_17babaa_odBoxOk 7
      ⟨545, 577, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_73 :
    m7a_17babaa_odBoxOk 7
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_74 :
    m7a_17babaa_odBoxOk 7
      ⟨609, 641, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_75 :
    m7a_17babaa_odBoxOk 7
      ⟨641, 673, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_76 :
    m7a_17babaa_odBoxOk 7
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_77 :
    m7a_17babaa_odBoxOk 7
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babaa_od7_78 :
    m7a_17babaa_odBoxOk 7
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babaa_pPos m7a_17babaa_pNeg m7a_17babaa_pPosCol m7a_17babaa_pNegCol
      4096 4099 10310 10315 8000 7
      48 1 8 1 m7a_17babaa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babaa_od7_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
