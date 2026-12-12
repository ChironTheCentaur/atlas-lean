/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR200Core

/-!
# Mixed Odd Chunk 9 for `[0.5135,0.51425]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m7hr2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2_00_od9_0 :
    m7hr2_00_odBoxOk 9
      ⟨160, 161, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_1 :
    m7hr2_00_odBoxOk 9
      ⟨161, 162, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_2 :
    m7hr2_00_odBoxOk 9
      ⟨324, 325, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_3 :
    m7hr2_00_odBoxOk 9
      ⟨325, 326, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_4 :
    m7hr2_00_odBoxOk 9
      ⟨326, 327, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_5 :
    m7hr2_00_odBoxOk 9
      ⟨327, 328, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_6 :
    m7hr2_00_odBoxOk 9
      ⟨328, 329, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_7 :
    m7hr2_00_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_8 :
    m7hr2_00_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_9 :
    m7hr2_00_odBoxOk 9
      ⟨331, 332, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_10 :
    m7hr2_00_odBoxOk 9
      ⟨332, 333, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_11 :
    m7hr2_00_odBoxOk 9
      ⟨333, 334, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_12 :
    m7hr2_00_odBoxOk 9
      ⟨334, 335, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_13 :
    m7hr2_00_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_14 :
    m7hr2_00_odBoxOk 9
      ⟨336, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_15 :
    m7hr2_00_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_16 :
    m7hr2_00_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_17 :
    m7hr2_00_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_18 :
    m7hr2_00_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_19 :
    m7hr2_00_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_20 :
    m7hr2_00_odBoxOk 9
      ⟨171, 172, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_21 :
    m7hr2_00_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_22 :
    m7hr2_00_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_23 :
    m7hr2_00_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_24 :
    m7hr2_00_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_25 :
    m7hr2_00_odBoxOk 9
      ⟨88, 89, 8, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_26 :
    m7hr2_00_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_27 :
    m7hr2_00_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_28 :
    m7hr2_00_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_29 :
    m7hr2_00_odBoxOk 9
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_30 :
    m7hr2_00_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_31 :
    m7hr2_00_odBoxOk 9
      ⟨47, 48, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_32 :
    m7hr2_00_odBoxOk 9
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_33 :
    m7hr2_00_odBoxOk 9
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_34 :
    m7hr2_00_odBoxOk 9
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_35 :
    m7hr2_00_odBoxOk 9
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_36 :
    m7hr2_00_odBoxOk 9
      ⟨52, 53, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_37 :
    m7hr2_00_odBoxOk 9
      ⟨53, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_38 :
    m7hr2_00_odBoxOk 9
      ⟨55, 57, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_39 :
    m7hr2_00_odBoxOk 9
      ⟨57, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_40 :
    m7hr2_00_odBoxOk 9
      ⟨59, 61, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_41 :
    m7hr2_00_odBoxOk 9
      ⟨61, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_42 :
    m7hr2_00_odBoxOk 9
      ⟨63, 65, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_43 :
    m7hr2_00_odBoxOk 9
      ⟨65, 67, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_44 :
    m7hr2_00_odBoxOk 9
      ⟨67, 69, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_45 :
    m7hr2_00_odBoxOk 9
      ⟨69, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_46 :
    m7hr2_00_odBoxOk 9
      ⟨73, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_47 :
    m7hr2_00_odBoxOk 9
      ⟨77, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_48 :
    m7hr2_00_odBoxOk 9
      ⟨81, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_49 :
    m7hr2_00_odBoxOk 9
      ⟨85, 89, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_50 :
    m7hr2_00_odBoxOk 9
      ⟨89, 93, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_51 :
    m7hr2_00_odBoxOk 9
      ⟨93, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_52 :
    m7hr2_00_odBoxOk 9
      ⟨97, 101, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_53 :
    m7hr2_00_odBoxOk 9
      ⟨101, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_54 :
    m7hr2_00_odBoxOk 9
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_55 :
    m7hr2_00_odBoxOk 9
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_56 :
    m7hr2_00_odBoxOk 9
      ⟨117, 125, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_57 :
    m7hr2_00_odBoxOk 9
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_58 :
    m7hr2_00_odBoxOk 9
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_59 :
    m7hr2_00_odBoxOk 9
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_60 :
    m7hr2_00_odBoxOk 9
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_61 :
    m7hr2_00_odBoxOk 9
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_62 :
    m7hr2_00_odBoxOk 9
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_63 :
    m7hr2_00_odBoxOk 9
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_00_od9_64 :
    m7hr2_00_odBoxOk 9
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7hr2_00_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_00_pPos m7hr2_00_pNeg m7hr2_00_pPosCol m7hr2_00_pNegCol
      2054 2057 5478 5483 4000 9
      48 1 10 1 m7hr2_00_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_00_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
