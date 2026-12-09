/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abaCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.35375,1.354688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbco_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aba_od7_0 :
    m7bbco_00aba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_1 :
    m7bbco_00aba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_2 :
    m7bbco_00aba_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_3 :
    m7bbco_00aba_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_4 :
    m7bbco_00aba_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_5 :
    m7bbco_00aba_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_6 :
    m7bbco_00aba_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_7 :
    m7bbco_00aba_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_8 :
    m7bbco_00aba_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_9 :
    m7bbco_00aba_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_10 :
    m7bbco_00aba_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_11 :
    m7bbco_00aba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_12 :
    m7bbco_00aba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_13 :
    m7bbco_00aba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_14 :
    m7bbco_00aba_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_15 :
    m7bbco_00aba_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_16 :
    m7bbco_00aba_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_17 :
    m7bbco_00aba_odBoxOk 7
      ⟨282, 283, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_18 :
    m7bbco_00aba_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_19 :
    m7bbco_00aba_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_20 :
    m7bbco_00aba_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_21 :
    m7bbco_00aba_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_22 :
    m7bbco_00aba_odBoxOk 7
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_23 :
    m7bbco_00aba_odBoxOk 7
      ⟨144, 145, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_24 :
    m7bbco_00aba_odBoxOk 7
      ⟨145, 146, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_25 :
    m7bbco_00aba_odBoxOk 7
      ⟨146, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_26 :
    m7bbco_00aba_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_27 :
    m7bbco_00aba_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_28 :
    m7bbco_00aba_odBoxOk 7
      ⟨149, 151, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_29 :
    m7bbco_00aba_odBoxOk 7
      ⟨151, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_30 :
    m7bbco_00aba_odBoxOk 7
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_31 :
    m7bbco_00aba_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_32 :
    m7bbco_00aba_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_33 :
    m7bbco_00aba_odBoxOk 7
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_34 :
    m7bbco_00aba_odBoxOk 7
      ⟨161, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_35 :
    m7bbco_00aba_odBoxOk 7
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_36 :
    m7bbco_00aba_odBoxOk 7
      ⟨169, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_37 :
    m7bbco_00aba_odBoxOk 7
      ⟨173, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_38 :
    m7bbco_00aba_odBoxOk 7
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_39 :
    m7bbco_00aba_odBoxOk 7
      ⟨181, 185, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_40 :
    m7bbco_00aba_odBoxOk 7
      ⟨185, 193, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_41 :
    m7bbco_00aba_odBoxOk 7
      ⟨193, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_42 :
    m7bbco_00aba_odBoxOk 7
      ⟨201, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_43 :
    m7bbco_00aba_odBoxOk 7
      ⟨209, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_44 :
    m7bbco_00aba_odBoxOk 7
      ⟨217, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_45 :
    m7bbco_00aba_odBoxOk 7
      ⟨225, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_46 :
    m7bbco_00aba_odBoxOk 7
      ⟨233, 241, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_47 :
    m7bbco_00aba_odBoxOk 7
      ⟨241, 249, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_48 :
    m7bbco_00aba_odBoxOk 7
      ⟨249, 265, 16, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_49 :
    m7bbco_00aba_odBoxOk 7
      ⟨265, 281, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_50 :
    m7bbco_00aba_odBoxOk 7
      ⟨281, 297, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_51 :
    m7bbco_00aba_odBoxOk 7
      ⟨297, 313, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_52 :
    m7bbco_00aba_odBoxOk 7
      ⟨313, 329, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_53 :
    m7bbco_00aba_odBoxOk 7
      ⟨329, 345, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_54 :
    m7bbco_00aba_odBoxOk 7
      ⟨345, 361, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_55 :
    m7bbco_00aba_odBoxOk 7
      ⟨361, 377, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_56 :
    m7bbco_00aba_odBoxOk 7
      ⟨377, 393, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_57 :
    m7bbco_00aba_odBoxOk 7
      ⟨393, 425, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_58 :
    m7bbco_00aba_odBoxOk 7
      ⟨425, 457, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_59 :
    m7bbco_00aba_odBoxOk 7
      ⟨457, 489, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_60 :
    m7bbco_00aba_odBoxOk 7
      ⟨489, 521, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_61 :
    m7bbco_00aba_odBoxOk 7
      ⟨521, 553, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_62 :
    m7bbco_00aba_odBoxOk 7
      ⟨553, 585, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_63 :
    m7bbco_00aba_odBoxOk 7
      ⟨585, 617, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_64 :
    m7bbco_00aba_odBoxOk 7
      ⟨617, 649, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_65 :
    m7bbco_00aba_odBoxOk 7
      ⟨649, 681, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_66 :
    m7bbco_00aba_odBoxOk 7
      ⟨681, 745, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od7_67 :
    m7bbco_00aba_odBoxOk 7
      ⟨745, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_00aba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 7
      48 1 8 1 m7bbco_00aba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od7_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
