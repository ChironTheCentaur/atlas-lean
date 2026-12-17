/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104bbbCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.40425,1.4045]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t11_04bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04bbb_od9_0 :
    m9t11_04bbb_odBoxOk 9
      ⟨80, 81, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_1 :
    m9t11_04bbb_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_2 :
    m9t11_04bbb_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_3 :
    m9t11_04bbb_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_4 :
    m9t11_04bbb_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_5 :
    m9t11_04bbb_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_6 :
    m9t11_04bbb_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_7 :
    m9t11_04bbb_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_8 :
    m9t11_04bbb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_9 :
    m9t11_04bbb_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_10 :
    m9t11_04bbb_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_11 :
    m9t11_04bbb_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_12 :
    m9t11_04bbb_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_13 :
    m9t11_04bbb_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_14 :
    m9t11_04bbb_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_15 :
    m9t11_04bbb_odBoxOk 9
      ⟨341, 342, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_16 :
    m9t11_04bbb_odBoxOk 9
      ⟨342, 343, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_17 :
    m9t11_04bbb_odBoxOk 9
      ⟨343, 344, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_18 :
    m9t11_04bbb_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_19 :
    m9t11_04bbb_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_20 :
    m9t11_04bbb_odBoxOk 9
      ⟨173, 174, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_21 :
    m9t11_04bbb_odBoxOk 9
      ⟨174, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_22 :
    m9t11_04bbb_odBoxOk 9
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_23 :
    m9t11_04bbb_odBoxOk 9
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_24 :
    m9t11_04bbb_odBoxOk 9
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_25 :
    m9t11_04bbb_odBoxOk 9
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_26 :
    m9t11_04bbb_odBoxOk 9
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_27 :
    m9t11_04bbb_odBoxOk 9
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_28 :
    m9t11_04bbb_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_29 :
    m9t11_04bbb_odBoxOk 9
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_30 :
    m9t11_04bbb_odBoxOk 9
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_31 :
    m9t11_04bbb_odBoxOk 9
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_32 :
    m9t11_04bbb_odBoxOk 9
      ⟨191, 195, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_33 :
    m9t11_04bbb_odBoxOk 9
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_34 :
    m9t11_04bbb_odBoxOk 9
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_35 :
    m9t11_04bbb_odBoxOk 9
      ⟨203, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_36 :
    m9t11_04bbb_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_37 :
    m9t11_04bbb_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_38 :
    m9t11_04bbb_odBoxOk 9
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_39 :
    m9t11_04bbb_odBoxOk 9
      ⟨219, 227, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_40 :
    m9t11_04bbb_odBoxOk 9
      ⟨227, 235, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_41 :
    m9t11_04bbb_odBoxOk 9
      ⟨235, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_42 :
    m9t11_04bbb_odBoxOk 9
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_43 :
    m9t11_04bbb_odBoxOk 9
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_44 :
    m9t11_04bbb_odBoxOk 9
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_45 :
    m9t11_04bbb_odBoxOk 9
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_46 :
    m9t11_04bbb_odBoxOk 9
      ⟨275, 291, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_47 :
    m9t11_04bbb_odBoxOk 9
      ⟨291, 307, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_48 :
    m9t11_04bbb_odBoxOk 9
      ⟨307, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_49 :
    m9t11_04bbb_odBoxOk 9
      ⟨323, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_50 :
    m9t11_04bbb_odBoxOk 9
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_51 :
    m9t11_04bbb_odBoxOk 9
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_52 :
    m9t11_04bbb_odBoxOk 9
      ⟨371, 387, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_53 :
    m9t11_04bbb_odBoxOk 9
      ⟨387, 419, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_54 :
    m9t11_04bbb_odBoxOk 9
      ⟨419, 451, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_55 :
    m9t11_04bbb_odBoxOk 9
      ⟨451, 483, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_56 :
    m9t11_04bbb_odBoxOk 9
      ⟨483, 515, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_57 :
    m9t11_04bbb_odBoxOk 9
      ⟨515, 547, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_58 :
    m9t11_04bbb_odBoxOk 9
      ⟨547, 579, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_59 :
    m9t11_04bbb_odBoxOk 9
      ⟨579, 611, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_60 :
    m9t11_04bbb_odBoxOk 9
      ⟨611, 675, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_61 :
    m9t11_04bbb_odBoxOk 9
      ⟨675, 739, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbb_od9_62 :
    m9t11_04bbb_odBoxOk 9
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t11_04bbb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbb_pPos m9t11_04bbb_pNeg m9t11_04bbb_pPosCol m9t11_04bbb_pNegCol
      2067 2068 5617 5618 4000 9
      48 1 10 1 m9t11_04bbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbb_od9_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
