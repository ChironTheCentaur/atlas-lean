/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA01Core

/-!
# Mixed Odd Chunk 9 for `[0.515,0.516]x[1.361563,1.363125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9aaa_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_01_od9_0 :
    m9aaa_01_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_1 :
    m9aaa_01_odBoxOk 9
      ⟨161, 162, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_2 :
    m9aaa_01_odBoxOk 9
      ⟨324, 325, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_3 :
    m9aaa_01_odBoxOk 9
      ⟨325, 326, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_4 :
    m9aaa_01_odBoxOk 9
      ⟨326, 327, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_5 :
    m9aaa_01_odBoxOk 9
      ⟨327, 328, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_6 :
    m9aaa_01_odBoxOk 9
      ⟨328, 329, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_7 :
    m9aaa_01_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_8 :
    m9aaa_01_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_9 :
    m9aaa_01_odBoxOk 9
      ⟨331, 332, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_10 :
    m9aaa_01_odBoxOk 9
      ⟨166, 167, 16, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_11 :
    m9aaa_01_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_12 :
    m9aaa_01_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_13 :
    m9aaa_01_odBoxOk 9
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_14 :
    m9aaa_01_odBoxOk 9
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_15 :
    m9aaa_01_odBoxOk 9
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_16 :
    m9aaa_01_odBoxOk 9
      ⟨86, 87, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_17 :
    m9aaa_01_odBoxOk 9
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_18 :
    m9aaa_01_odBoxOk 9
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_19 :
    m9aaa_01_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_20 :
    m9aaa_01_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_21 :
    m9aaa_01_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_22 :
    m9aaa_01_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_23 :
    m9aaa_01_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_24 :
    m9aaa_01_odBoxOk 9
      ⟨47, 48, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_25 :
    m9aaa_01_odBoxOk 9
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_26 :
    m9aaa_01_odBoxOk 9
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_27 :
    m9aaa_01_odBoxOk 9
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_28 :
    m9aaa_01_odBoxOk 9
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_29 :
    m9aaa_01_odBoxOk 9
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_30 :
    m9aaa_01_odBoxOk 9
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_31 :
    m9aaa_01_odBoxOk 9
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_32 :
    m9aaa_01_odBoxOk 9
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_33 :
    m9aaa_01_odBoxOk 9
      ⟨28, 29, 2, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_34 :
    m9aaa_01_odBoxOk 9
      ⟨29, 30, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_35 :
    m9aaa_01_odBoxOk 9
      ⟨30, 31, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_36 :
    m9aaa_01_odBoxOk 9
      ⟨31, 32, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_37 :
    m9aaa_01_odBoxOk 9
      ⟨32, 33, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_38 :
    m9aaa_01_odBoxOk 9
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_39 :
    m9aaa_01_odBoxOk 9
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_40 :
    m9aaa_01_odBoxOk 9
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_41 :
    m9aaa_01_odBoxOk 9
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_42 :
    m9aaa_01_odBoxOk 9
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_43 :
    m9aaa_01_odBoxOk 9
      ⟨19, 20, 1, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_44 :
    m9aaa_01_odBoxOk 9
      ⟨20, 21, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_45 :
    m9aaa_01_odBoxOk 9
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_46 :
    m9aaa_01_odBoxOk 9
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_47 :
    m9aaa_01_odBoxOk 9
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_48 :
    m9aaa_01_odBoxOk 9
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_49 :
    m9aaa_01_odBoxOk 9
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_50 :
    m9aaa_01_odBoxOk 9
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_51 :
    m9aaa_01_odBoxOk 9
      ⟨27, 29, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_52 :
    m9aaa_01_odBoxOk 9
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_53 :
    m9aaa_01_odBoxOk 9
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_54 :
    m9aaa_01_odBoxOk 9
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_55 :
    m9aaa_01_odBoxOk 9
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_56 :
    m9aaa_01_odBoxOk 9
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_57 :
    m9aaa_01_odBoxOk 9
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_58 :
    m9aaa_01_odBoxOk 9
      ⟨41, 45, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od9_59 :
    m9aaa_01_odBoxOk 9
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_01_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 9
      48 1 10 1 m9aaa_01_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od9_59 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
