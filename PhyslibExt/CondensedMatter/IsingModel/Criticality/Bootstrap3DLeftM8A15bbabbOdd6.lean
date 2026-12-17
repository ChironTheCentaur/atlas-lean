/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabbCore

/-!
# Mixed Odd Chunk 6 for `[0.51525,0.5155]x[1.279375,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8a_15bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_15bbabb_od6_0 :
    m8a_15bbabb_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_1 :
    m8a_15bbabb_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_2 :
    m8a_15bbabb_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_3 :
    m8a_15bbabb_odBoxOk 6
      ⟨115, 116, 16, 41, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_4 :
    m8a_15bbabb_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_5 :
    m8a_15bbabb_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_6 :
    m8a_15bbabb_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_7 :
    m8a_15bbabb_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_8 :
    m8a_15bbabb_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_9 :
    m8a_15bbabb_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_10 :
    m8a_15bbabb_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_11 :
    m8a_15bbabb_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_12 :
    m8a_15bbabb_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_13 :
    m8a_15bbabb_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_14 :
    m8a_15bbabb_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_15 :
    m8a_15bbabb_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_16 :
    m8a_15bbabb_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_17 :
    m8a_15bbabb_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_18 :
    m8a_15bbabb_odBoxOk 6
      ⟨123, 124, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_19 :
    m8a_15bbabb_odBoxOk 6
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_20 :
    m8a_15bbabb_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_21 :
    m8a_15bbabb_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_22 :
    m8a_15bbabb_odBoxOk 6
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_23 :
    m8a_15bbabb_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_24 :
    m8a_15bbabb_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_25 :
    m8a_15bbabb_odBoxOk 6
      ⟨65, 66, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_26 :
    m8a_15bbabb_odBoxOk 6
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_27 :
    m8a_15bbabb_odBoxOk 6
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_28 :
    m8a_15bbabb_odBoxOk 6
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_29 :
    m8a_15bbabb_odBoxOk 6
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_30 :
    m8a_15bbabb_odBoxOk 6
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_31 :
    m8a_15bbabb_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_32 :
    m8a_15bbabb_odBoxOk 6
      ⟨36, 37, 4, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_33 :
    m8a_15bbabb_odBoxOk 6
      ⟨37, 38, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_34 :
    m8a_15bbabb_odBoxOk 6
      ⟨38, 39, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_35 :
    m8a_15bbabb_odBoxOk 6
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_36 :
    m8a_15bbabb_odBoxOk 6
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_37 :
    m8a_15bbabb_odBoxOk 6
      ⟨41, 42, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_38 :
    m8a_15bbabb_odBoxOk 6
      ⟨42, 43, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_39 :
    m8a_15bbabb_odBoxOk 6
      ⟨43, 44, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_40 :
    m8a_15bbabb_odBoxOk 6
      ⟨22, 23, 2, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_41 :
    m8a_15bbabb_odBoxOk 6
      ⟨23, 24, 2, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_42 :
    m8a_15bbabb_odBoxOk 6
      ⟨24, 25, 2, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_43 :
    m8a_15bbabb_odBoxOk 6
      ⟨25, 26, 2, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_44 :
    m8a_15bbabb_odBoxOk 6
      ⟨26, 27, 2, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_45 :
    m8a_15bbabb_odBoxOk 6
      ⟨27, 28, 2, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_46 :
    m8a_15bbabb_odBoxOk 6
      ⟨28, 29, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_47 :
    m8a_15bbabb_odBoxOk 6
      ⟨29, 31, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_48 :
    m8a_15bbabb_odBoxOk 6
      ⟨31, 33, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_49 :
    m8a_15bbabb_odBoxOk 6
      ⟨33, 35, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_50 :
    m8a_15bbabb_odBoxOk 6
      ⟨35, 37, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_51 :
    m8a_15bbabb_odBoxOk 6
      ⟨37, 39, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_52 :
    m8a_15bbabb_odBoxOk 6
      ⟨39, 41, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_53 :
    m8a_15bbabb_odBoxOk 6
      ⟨41, 43, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_54 :
    m8a_15bbabb_odBoxOk 6
      ⟨43, 47, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_55 :
    m8a_15bbabb_odBoxOk 6
      ⟨47, 51, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_56 :
    m8a_15bbabb_odBoxOk 6
      ⟨51, 55, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_57 :
    m8a_15bbabb_odBoxOk 6
      ⟨55, 59, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_58 :
    m8a_15bbabb_odBoxOk 6
      ⟨59, 63, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_59 :
    m8a_15bbabb_odBoxOk 6
      ⟨63, 67, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_60 :
    m8a_15bbabb_odBoxOk 6
      ⟨67, 71, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_61 :
    m8a_15bbabb_odBoxOk 6
      ⟨71, 79, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_62 :
    m8a_15bbabb_odBoxOk 6
      ⟨79, 87, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_63 :
    m8a_15bbabb_odBoxOk 6
      ⟨87, 95, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od6_64 :
    m8a_15bbabb_odBoxOk 6
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_15bbabb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 6
      48 1 7 1 m8a_15bbabb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od6_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
