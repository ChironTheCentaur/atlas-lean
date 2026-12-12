/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.51425,0.515]x[1.351875,1.352812]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7bblo_10bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10bba_od1_0 :
    m7bblo_10bba_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_1 :
    m7bblo_10bba_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_2 :
    m7bblo_10bba_odBoxOk 1
      ⟨18, 19, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_3 :
    m7bblo_10bba_odBoxOk 1
      ⟨19, 20, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_4 :
    m7bblo_10bba_odBoxOk 1
      ⟨20, 21, 8, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_5 :
    m7bblo_10bba_odBoxOk 1
      ⟨21, 22, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_6 :
    m7bblo_10bba_odBoxOk 1
      ⟨22, 23, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_7 :
    m7bblo_10bba_odBoxOk 1
      ⟨23, 24, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_8 :
    m7bblo_10bba_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_9 :
    m7bblo_10bba_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_10 :
    m7bblo_10bba_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_11 :
    m7bblo_10bba_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_12 :
    m7bblo_10bba_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_13 :
    m7bblo_10bba_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_14 :
    m7bblo_10bba_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_15 :
    m7bblo_10bba_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_16 :
    m7bblo_10bba_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_17 :
    m7bblo_10bba_odBoxOk 1
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_18 :
    m7bblo_10bba_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_19 :
    m7bblo_10bba_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_20 :
    m7bblo_10bba_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_21 :
    m7bblo_10bba_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_22 :
    m7bblo_10bba_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_23 :
    m7bblo_10bba_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_24 :
    m7bblo_10bba_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_25 :
    m7bblo_10bba_odBoxOk 1
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_26 :
    m7bblo_10bba_odBoxOk 1
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_27 :
    m7bblo_10bba_odBoxOk 1
      ⟨43, 45, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_28 :
    m7bblo_10bba_odBoxOk 1
      ⟨45, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_29 :
    m7bblo_10bba_odBoxOk 1
      ⟨47, 49, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_30 :
    m7bblo_10bba_odBoxOk 1
      ⟨49, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_31 :
    m7bblo_10bba_odBoxOk 1
      ⟨51, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_32 :
    m7bblo_10bba_odBoxOk 1
      ⟨53, 55, 8, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_33 :
    m7bblo_10bba_odBoxOk 1
      ⟨55, 57, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_34 :
    m7bblo_10bba_odBoxOk 1
      ⟨57, 59, 8, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_35 :
    m7bblo_10bba_odBoxOk 1
      ⟨59, 61, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_36 :
    m7bblo_10bba_odBoxOk 1
      ⟨61, 65, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_37 :
    m7bblo_10bba_odBoxOk 1
      ⟨65, 69, 8, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_38 :
    m7bblo_10bba_odBoxOk 1
      ⟨69, 73, 8, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_39 :
    m7bblo_10bba_odBoxOk 1
      ⟨73, 77, 8, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_40 :
    m7bblo_10bba_odBoxOk 1
      ⟨77, 81, 8, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_41 :
    m7bblo_10bba_odBoxOk 1
      ⟨81, 85, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_42 :
    m7bblo_10bba_odBoxOk 1
      ⟨85, 89, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_43 :
    m7bblo_10bba_odBoxOk 1
      ⟨89, 93, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_44 :
    m7bblo_10bba_odBoxOk 1
      ⟨93, 97, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_45 :
    m7bblo_10bba_odBoxOk 1
      ⟨97, 105, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_46 :
    m7bblo_10bba_odBoxOk 1
      ⟨105, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_47 :
    m7bblo_10bba_odBoxOk 1
      ⟨113, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_48 :
    m7bblo_10bba_odBoxOk 1
      ⟨121, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_49 :
    m7bblo_10bba_odBoxOk 1
      ⟨129, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_50 :
    m7bblo_10bba_odBoxOk 1
      ⟨137, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_51 :
    m7bblo_10bba_odBoxOk 1
      ⟨145, 153, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_52 :
    m7bblo_10bba_odBoxOk 1
      ⟨153, 161, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_53 :
    m7bblo_10bba_odBoxOk 1
      ⟨161, 177, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_54 :
    m7bblo_10bba_odBoxOk 1
      ⟨177, 193, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_55 :
    m7bblo_10bba_odBoxOk 1
      ⟨193, 209, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_56 :
    m7bblo_10bba_odBoxOk 1
      ⟨209, 225, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_57 :
    m7bblo_10bba_odBoxOk 1
      ⟨225, 241, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_58 :
    m7bblo_10bba_odBoxOk 1
      ⟨241, 257, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_59 :
    m7bblo_10bba_odBoxOk 1
      ⟨257, 273, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_60 :
    m7bblo_10bba_odBoxOk 1
      ⟨273, 289, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_61 :
    m7bblo_10bba_odBoxOk 1
      ⟨289, 321, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_62 :
    m7bblo_10bba_odBoxOk 1
      ⟨321, 353, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od1_63 :
    m7bblo_10bba_odBoxOk 1
      ⟨353, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bblo_10bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 1
      48 1 2 1 m7bblo_10bba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od1_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
