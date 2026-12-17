/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbCore

/-!
# Mixed Odd Chunk 6 for `[0.51735,0.5177]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b3a_09bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbabb_od6_0 :
    b3a_09bbabb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_1 :
    b3a_09bbabb_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_2 :
    b3a_09bbabb_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_3 :
    b3a_09bbabb_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_4 :
    b3a_09bbabb_odBoxOk 6
      ⟨116, 117, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_5 :
    b3a_09bbabb_odBoxOk 6
      ⟨117, 118, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_6 :
    b3a_09bbabb_odBoxOk 6
      ⟨118, 119, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_7 :
    b3a_09bbabb_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_8 :
    b3a_09bbabb_odBoxOk 6
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_9 :
    b3a_09bbabb_odBoxOk 6
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_10 :
    b3a_09bbabb_odBoxOk 6
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_11 :
    b3a_09bbabb_odBoxOk 6
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_12 :
    b3a_09bbabb_odBoxOk 6
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_13 :
    b3a_09bbabb_odBoxOk 6
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_14 :
    b3a_09bbabb_odBoxOk 6
      ⟨63, 64, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_15 :
    b3a_09bbabb_odBoxOk 6
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_16 :
    b3a_09bbabb_odBoxOk 6
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_17 :
    b3a_09bbabb_odBoxOk 6
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_18 :
    b3a_09bbabb_odBoxOk 6
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_19 :
    b3a_09bbabb_odBoxOk 6
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_20 :
    b3a_09bbabb_odBoxOk 6
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_21 :
    b3a_09bbabb_odBoxOk 6
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_22 :
    b3a_09bbabb_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_23 :
    b3a_09bbabb_odBoxOk 6
      ⟨72, 73, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_24 :
    b3a_09bbabb_odBoxOk 6
      ⟨73, 75, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_25 :
    b3a_09bbabb_odBoxOk 6
      ⟨75, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_26 :
    b3a_09bbabb_odBoxOk 6
      ⟨77, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_27 :
    b3a_09bbabb_odBoxOk 6
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_28 :
    b3a_09bbabb_odBoxOk 6
      ⟨81, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_29 :
    b3a_09bbabb_odBoxOk 6
      ⟨83, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_30 :
    b3a_09bbabb_odBoxOk 6
      ⟨85, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_31 :
    b3a_09bbabb_odBoxOk 6
      ⟨87, 89, 8, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_32 :
    b3a_09bbabb_odBoxOk 6
      ⟨89, 91, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_33 :
    b3a_09bbabb_odBoxOk 6
      ⟨91, 93, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_34 :
    b3a_09bbabb_odBoxOk 6
      ⟨93, 97, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_35 :
    b3a_09bbabb_odBoxOk 6
      ⟨97, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_36 :
    b3a_09bbabb_odBoxOk 6
      ⟨101, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_37 :
    b3a_09bbabb_odBoxOk 6
      ⟨105, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_38 :
    b3a_09bbabb_odBoxOk 6
      ⟨109, 113, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_39 :
    b3a_09bbabb_odBoxOk 6
      ⟨113, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_40 :
    b3a_09bbabb_odBoxOk 6
      ⟨117, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_41 :
    b3a_09bbabb_odBoxOk 6
      ⟨121, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_42 :
    b3a_09bbabb_odBoxOk 6
      ⟨125, 129, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_43 :
    b3a_09bbabb_odBoxOk 6
      ⟨129, 137, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_44 :
    b3a_09bbabb_odBoxOk 6
      ⟨137, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_45 :
    b3a_09bbabb_odBoxOk 6
      ⟨145, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_46 :
    b3a_09bbabb_odBoxOk 6
      ⟨153, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_47 :
    b3a_09bbabb_odBoxOk 6
      ⟨161, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_48 :
    b3a_09bbabb_odBoxOk 6
      ⟨169, 177, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_49 :
    b3a_09bbabb_odBoxOk 6
      ⟨177, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_50 :
    b3a_09bbabb_odBoxOk 6
      ⟨185, 193, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_51 :
    b3a_09bbabb_odBoxOk 6
      ⟨193, 201, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_52 :
    b3a_09bbabb_odBoxOk 6
      ⟨201, 217, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_53 :
    b3a_09bbabb_odBoxOk 6
      ⟨217, 233, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_54 :
    b3a_09bbabb_odBoxOk 6
      ⟨233, 249, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_55 :
    b3a_09bbabb_odBoxOk 6
      ⟨249, 265, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_56 :
    b3a_09bbabb_odBoxOk 6
      ⟨265, 281, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_57 :
    b3a_09bbabb_odBoxOk 6
      ⟨281, 297, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_58 :
    b3a_09bbabb_odBoxOk 6
      ⟨297, 313, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_59 :
    b3a_09bbabb_odBoxOk 6
      ⟨313, 329, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_60 :
    b3a_09bbabb_odBoxOk 6
      ⟨329, 345, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_61 :
    b3a_09bbabb_odBoxOk 6
      ⟨345, 377, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od6_62 :
    b3a_09bbabb_odBoxOk 6
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_09bbabb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 6
      48 1 7 1 b3a_09bbabb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od6_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
