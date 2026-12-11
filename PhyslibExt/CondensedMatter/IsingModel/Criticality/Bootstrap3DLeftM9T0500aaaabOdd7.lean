/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500aaaabCore

/-!
# Mixed Odd Chunk 7 for `[0.515,0.515125]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t05_00aaaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_00aaaab_od7_0 :
    m9t05_00aaaab_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_1 :
    m9t05_00aaaab_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_2 :
    m9t05_00aaaab_odBoxOk 7
      ⟨66, 67, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_3 :
    m9t05_00aaaab_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_4 :
    m9t05_00aaaab_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_5 :
    m9t05_00aaaab_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_6 :
    m9t05_00aaaab_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_7 :
    m9t05_00aaaab_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_8 :
    m9t05_00aaaab_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_9 :
    m9t05_00aaaab_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_10 :
    m9t05_00aaaab_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_11 :
    m9t05_00aaaab_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_12 :
    m9t05_00aaaab_odBoxOk 7
      ⟨281, 282, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_13 :
    m9t05_00aaaab_odBoxOk 7
      ⟨282, 283, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_14 :
    m9t05_00aaaab_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_15 :
    m9t05_00aaaab_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_16 :
    m9t05_00aaaab_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_17 :
    m9t05_00aaaab_odBoxOk 7
      ⟨143, 144, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_18 :
    m9t05_00aaaab_odBoxOk 7
      ⟨144, 145, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_19 :
    m9t05_00aaaab_odBoxOk 7
      ⟨145, 146, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_20 :
    m9t05_00aaaab_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_21 :
    m9t05_00aaaab_odBoxOk 7
      ⟨147, 149, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_22 :
    m9t05_00aaaab_odBoxOk 7
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_23 :
    m9t05_00aaaab_odBoxOk 7
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_24 :
    m9t05_00aaaab_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_25 :
    m9t05_00aaaab_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_26 :
    m9t05_00aaaab_odBoxOk 7
      ⟨157, 161, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_27 :
    m9t05_00aaaab_odBoxOk 7
      ⟨161, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_28 :
    m9t05_00aaaab_odBoxOk 7
      ⟨165, 169, 16, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_29 :
    m9t05_00aaaab_odBoxOk 7
      ⟨169, 173, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_30 :
    m9t05_00aaaab_odBoxOk 7
      ⟨173, 177, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_31 :
    m9t05_00aaaab_odBoxOk 7
      ⟨177, 181, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_32 :
    m9t05_00aaaab_odBoxOk 7
      ⟨181, 185, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_33 :
    m9t05_00aaaab_odBoxOk 7
      ⟨185, 193, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_34 :
    m9t05_00aaaab_odBoxOk 7
      ⟨193, 201, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_35 :
    m9t05_00aaaab_odBoxOk 7
      ⟨201, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_36 :
    m9t05_00aaaab_odBoxOk 7
      ⟨209, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_37 :
    m9t05_00aaaab_odBoxOk 7
      ⟨217, 225, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_38 :
    m9t05_00aaaab_odBoxOk 7
      ⟨225, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_39 :
    m9t05_00aaaab_odBoxOk 7
      ⟨233, 241, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_40 :
    m9t05_00aaaab_odBoxOk 7
      ⟨241, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_41 :
    m9t05_00aaaab_odBoxOk 7
      ⟨249, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_42 :
    m9t05_00aaaab_odBoxOk 7
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_43 :
    m9t05_00aaaab_odBoxOk 7
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_44 :
    m9t05_00aaaab_odBoxOk 7
      ⟨273, 289, 16, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_45 :
    m9t05_00aaaab_odBoxOk 7
      ⟨289, 305, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_46 :
    m9t05_00aaaab_odBoxOk 7
      ⟨305, 321, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_47 :
    m9t05_00aaaab_odBoxOk 7
      ⟨321, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_48 :
    m9t05_00aaaab_odBoxOk 7
      ⟨337, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_49 :
    m9t05_00aaaab_odBoxOk 7
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_50 :
    m9t05_00aaaab_odBoxOk 7
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_51 :
    m9t05_00aaaab_odBoxOk 7
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_52 :
    m9t05_00aaaab_odBoxOk 7
      ⟨401, 417, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_53 :
    m9t05_00aaaab_odBoxOk 7
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_54 :
    m9t05_00aaaab_odBoxOk 7
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_55 :
    m9t05_00aaaab_odBoxOk 7
      ⟨449, 481, 16, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_56 :
    m9t05_00aaaab_odBoxOk 7
      ⟨481, 513, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_57 :
    m9t05_00aaaab_odBoxOk 7
      ⟨513, 545, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_58 :
    m9t05_00aaaab_odBoxOk 7
      ⟨545, 577, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_59 :
    m9t05_00aaaab_odBoxOk 7
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_60 :
    m9t05_00aaaab_odBoxOk 7
      ⟨609, 641, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_61 :
    m9t05_00aaaab_odBoxOk 7
      ⟨641, 673, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_62 :
    m9t05_00aaaab_odBoxOk 7
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_63 :
    m9t05_00aaaab_odBoxOk 7
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od7_64 :
    m9t05_00aaaab_odBoxOk 7
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_00aaaab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 7
      48 1 8 1 m9t05_00aaaab_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od7_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
