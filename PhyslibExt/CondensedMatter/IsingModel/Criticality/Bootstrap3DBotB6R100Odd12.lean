/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R100Core

/-!
# Mixed Odd Chunk 12 for `[0.517,0.5177]x[1.3965,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..12]` for `b6r1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_00_od12_0 :
    b6r1_00_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_1 :
    b6r1_00_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_2 :
    b6r1_00_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_3 :
    b6r1_00_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_4 :
    b6r1_00_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_5 :
    b6r1_00_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_6 :
    b6r1_00_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_7 :
    b6r1_00_odBoxOk 12
      ⟨111, 112, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_8 :
    b6r1_00_odBoxOk 12
      ⟨112, 113, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_9 :
    b6r1_00_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_10 :
    b6r1_00_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_11 :
    b6r1_00_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_12 :
    b6r1_00_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_13 :
    b6r1_00_odBoxOk 12
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_14 :
    b6r1_00_odBoxOk 12
      ⟨118, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_15 :
    b6r1_00_odBoxOk 12
      ⟨119, 120, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_16 :
    b6r1_00_odBoxOk 12
      ⟨120, 121, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_17 :
    b6r1_00_odBoxOk 12
      ⟨121, 122, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_18 :
    b6r1_00_odBoxOk 12
      ⟨122, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_19 :
    b6r1_00_odBoxOk 12
      ⟨123, 124, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_20 :
    b6r1_00_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_21 :
    b6r1_00_odBoxOk 12
      ⟨125, 127, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_22 :
    b6r1_00_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_23 :
    b6r1_00_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_24 :
    b6r1_00_odBoxOk 12
      ⟨131, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_25 :
    b6r1_00_odBoxOk 12
      ⟨133, 135, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_26 :
    b6r1_00_odBoxOk 12
      ⟨135, 137, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_27 :
    b6r1_00_odBoxOk 12
      ⟨137, 139, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_28 :
    b6r1_00_odBoxOk 12
      ⟨139, 141, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_29 :
    b6r1_00_odBoxOk 12
      ⟨141, 143, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_30 :
    b6r1_00_odBoxOk 12
      ⟨143, 145, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_31 :
    b6r1_00_odBoxOk 12
      ⟨145, 147, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_32 :
    b6r1_00_odBoxOk 12
      ⟨147, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_33 :
    b6r1_00_odBoxOk 12
      ⟨149, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_34 :
    b6r1_00_odBoxOk 12
      ⟨151, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_35 :
    b6r1_00_odBoxOk 12
      ⟨153, 157, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_36 :
    b6r1_00_odBoxOk 12
      ⟨157, 161, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_37 :
    b6r1_00_odBoxOk 12
      ⟨161, 165, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_38 :
    b6r1_00_odBoxOk 12
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_39 :
    b6r1_00_odBoxOk 12
      ⟨169, 173, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_40 :
    b6r1_00_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_41 :
    b6r1_00_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_42 :
    b6r1_00_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_43 :
    b6r1_00_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_44 :
    b6r1_00_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_45 :
    b6r1_00_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_46 :
    b6r1_00_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_47 :
    b6r1_00_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_48 :
    b6r1_00_odBoxOk 12
      ⟨205, 213, 8, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_49 :
    b6r1_00_odBoxOk 12
      ⟨213, 221, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_50 :
    b6r1_00_odBoxOk 12
      ⟨221, 229, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_51 :
    b6r1_00_odBoxOk 12
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_52 :
    b6r1_00_odBoxOk 12
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_53 :
    b6r1_00_odBoxOk 12
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_54 :
    b6r1_00_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_55 :
    b6r1_00_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_56 :
    b6r1_00_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_57 :
    b6r1_00_odBoxOk 12
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_58 :
    b6r1_00_odBoxOk 12
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_59 :
    b6r1_00_odBoxOk 12
      ⟨293, 301, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_60 :
    b6r1_00_odBoxOk 12
      ⟨301, 309, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_61 :
    b6r1_00_odBoxOk 12
      ⟨309, 317, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_62 :
    b6r1_00_odBoxOk 12
      ⟨317, 325, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_63 :
    b6r1_00_odBoxOk 12
      ⟨325, 341, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_64 :
    b6r1_00_odBoxOk 12
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_65 :
    b6r1_00_odBoxOk 12
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_00_od12_66 :
    b6r1_00_odBoxOk 12
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_00_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_00_pPos b6r1_00_pNeg b6r1_00_pPosCol b6r1_00_pNegCol
      5170 5177 13965 13970 10000 12
      48 1 13 1 b6r1_00_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_00_od12_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
