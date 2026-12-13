/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Mixed Odd Chunk 11 for `[0.517,0.517044]x[1.397375,1.397438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..16]` for `b6r1_01aababaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_01aababaa_od12_0 :
    b6r1_01aababaa_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_1 :
    b6r1_01aababaa_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_2 :
    b6r1_01aababaa_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_3 :
    b6r1_01aababaa_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_4 :
    b6r1_01aababaa_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_5 :
    b6r1_01aababaa_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_6 :
    b6r1_01aababaa_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_7 :
    b6r1_01aababaa_odBoxOk 12
      ⟨111, 112, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_8 :
    b6r1_01aababaa_odBoxOk 12
      ⟨112, 113, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_9 :
    b6r1_01aababaa_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_10 :
    b6r1_01aababaa_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_11 :
    b6r1_01aababaa_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_12 :
    b6r1_01aababaa_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_13 :
    b6r1_01aababaa_odBoxOk 12
      ⟨117, 118, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_14 :
    b6r1_01aababaa_odBoxOk 12
      ⟨118, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_15 :
    b6r1_01aababaa_odBoxOk 12
      ⟨119, 120, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_16 :
    b6r1_01aababaa_odBoxOk 12
      ⟨120, 121, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_17 :
    b6r1_01aababaa_odBoxOk 12
      ⟨121, 122, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_18 :
    b6r1_01aababaa_odBoxOk 12
      ⟨122, 123, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_19 :
    b6r1_01aababaa_odBoxOk 12
      ⟨123, 124, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_20 :
    b6r1_01aababaa_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_21 :
    b6r1_01aababaa_odBoxOk 12
      ⟨125, 127, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_22 :
    b6r1_01aababaa_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_23 :
    b6r1_01aababaa_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_24 :
    b6r1_01aababaa_odBoxOk 12
      ⟨131, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_25 :
    b6r1_01aababaa_odBoxOk 12
      ⟨133, 135, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_26 :
    b6r1_01aababaa_odBoxOk 12
      ⟨135, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_27 :
    b6r1_01aababaa_odBoxOk 12
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_28 :
    b6r1_01aababaa_odBoxOk 12
      ⟨139, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_29 :
    b6r1_01aababaa_odBoxOk 12
      ⟨141, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_30 :
    b6r1_01aababaa_odBoxOk 12
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_31 :
    b6r1_01aababaa_odBoxOk 12
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_32 :
    b6r1_01aababaa_odBoxOk 12
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_33 :
    b6r1_01aababaa_odBoxOk 12
      ⟨149, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_34 :
    b6r1_01aababaa_odBoxOk 12
      ⟨151, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_35 :
    b6r1_01aababaa_odBoxOk 12
      ⟨153, 157, 8, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_36 :
    b6r1_01aababaa_odBoxOk 12
      ⟨157, 161, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_37 :
    b6r1_01aababaa_odBoxOk 12
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_38 :
    b6r1_01aababaa_odBoxOk 12
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_39 :
    b6r1_01aababaa_odBoxOk 12
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_40 :
    b6r1_01aababaa_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_41 :
    b6r1_01aababaa_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_42 :
    b6r1_01aababaa_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_43 :
    b6r1_01aababaa_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_44 :
    b6r1_01aababaa_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_45 :
    b6r1_01aababaa_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_46 :
    b6r1_01aababaa_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_47 :
    b6r1_01aababaa_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_48 :
    b6r1_01aababaa_odBoxOk 12
      ⟨205, 213, 8, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_49 :
    b6r1_01aababaa_odBoxOk 12
      ⟨213, 221, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_50 :
    b6r1_01aababaa_odBoxOk 12
      ⟨221, 229, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_51 :
    b6r1_01aababaa_odBoxOk 12
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_52 :
    b6r1_01aababaa_odBoxOk 12
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_53 :
    b6r1_01aababaa_odBoxOk 12
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_54 :
    b6r1_01aababaa_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_55 :
    b6r1_01aababaa_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_56 :
    b6r1_01aababaa_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_57 :
    b6r1_01aababaa_odBoxOk 12
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_58 :
    b6r1_01aababaa_odBoxOk 12
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_59 :
    b6r1_01aababaa_odBoxOk 12
      ⟨293, 301, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_60 :
    b6r1_01aababaa_odBoxOk 12
      ⟨301, 309, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_61 :
    b6r1_01aababaa_odBoxOk 12
      ⟨309, 317, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_62 :
    b6r1_01aababaa_odBoxOk 12
      ⟨317, 325, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_63 :
    b6r1_01aababaa_odBoxOk 12
      ⟨325, 341, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_64 :
    b6r1_01aababaa_odBoxOk 12
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_65 :
    b6r1_01aababaa_odBoxOk 12
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od12_66 :
    b6r1_01aababaa_odBoxOk 12
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 12
      48 1 13 1 b6r1_01aababaa_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od12_66 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od13_0 :
    b6r1_01aababaa_odBoxOk 13
      ⟨112, 113, 8, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_1 :
    b6r1_01aababaa_odBoxOk 13
      ⟨113, 114, 8, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_2 :
    b6r1_01aababaa_odBoxOk 13
      ⟨114, 115, 8, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_3 :
    b6r1_01aababaa_odBoxOk 13
      ⟨115, 116, 8, 34, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_4 :
    b6r1_01aababaa_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_5 :
    b6r1_01aababaa_odBoxOk 13
      ⟨117, 118, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_6 :
    b6r1_01aababaa_odBoxOk 13
      ⟨118, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_7 :
    b6r1_01aababaa_odBoxOk 13
      ⟨119, 120, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_8 :
    b6r1_01aababaa_odBoxOk 13
      ⟨60, 61, 4, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_9 :
    b6r1_01aababaa_odBoxOk 13
      ⟨61, 62, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_10 :
    b6r1_01aababaa_odBoxOk 13
      ⟨62, 63, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_11 :
    b6r1_01aababaa_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_12 :
    b6r1_01aababaa_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_13 :
    b6r1_01aababaa_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_14 :
    b6r1_01aababaa_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_15 :
    b6r1_01aababaa_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_16 :
    b6r1_01aababaa_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_17 :
    b6r1_01aababaa_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_18 :
    b6r1_01aababaa_odBoxOk 13
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_19 :
    b6r1_01aababaa_odBoxOk 13
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_20 :
    b6r1_01aababaa_odBoxOk 13
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_21 :
    b6r1_01aababaa_odBoxOk 13
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_22 :
    b6r1_01aababaa_odBoxOk 13
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_23 :
    b6r1_01aababaa_odBoxOk 13
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_24 :
    b6r1_01aababaa_odBoxOk 13
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_25 :
    b6r1_01aababaa_odBoxOk 13
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_26 :
    b6r1_01aababaa_odBoxOk 13
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_27 :
    b6r1_01aababaa_odBoxOk 13
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_28 :
    b6r1_01aababaa_odBoxOk 13
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_29 :
    b6r1_01aababaa_odBoxOk 13
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_30 :
    b6r1_01aababaa_odBoxOk 13
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_31 :
    b6r1_01aababaa_odBoxOk 13
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_32 :
    b6r1_01aababaa_odBoxOk 13
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_33 :
    b6r1_01aababaa_odBoxOk 13
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_34 :
    b6r1_01aababaa_odBoxOk 13
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_35 :
    b6r1_01aababaa_odBoxOk 13
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_36 :
    b6r1_01aababaa_odBoxOk 13
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_37 :
    b6r1_01aababaa_odBoxOk 13
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_38 :
    b6r1_01aababaa_odBoxOk 13
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_39 :
    b6r1_01aababaa_odBoxOk 13
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_40 :
    b6r1_01aababaa_odBoxOk 13
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_41 :
    b6r1_01aababaa_odBoxOk 13
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_42 :
    b6r1_01aababaa_odBoxOk 13
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_43 :
    b6r1_01aababaa_odBoxOk 13
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_44 :
    b6r1_01aababaa_odBoxOk 13
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_45 :
    b6r1_01aababaa_odBoxOk 13
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_46 :
    b6r1_01aababaa_odBoxOk 13
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_47 :
    b6r1_01aababaa_odBoxOk 13
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_48 :
    b6r1_01aababaa_odBoxOk 13
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_49 :
    b6r1_01aababaa_odBoxOk 13
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_50 :
    b6r1_01aababaa_odBoxOk 13
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_51 :
    b6r1_01aababaa_odBoxOk 13
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_52 :
    b6r1_01aababaa_odBoxOk 13
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_53 :
    b6r1_01aababaa_odBoxOk 13
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_54 :
    b6r1_01aababaa_odBoxOk 13
      ⟨34, 35, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_55 :
    b6r1_01aababaa_odBoxOk 13
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_56 :
    b6r1_01aababaa_odBoxOk 13
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_57 :
    b6r1_01aababaa_odBoxOk 13
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_58 :
    b6r1_01aababaa_odBoxOk 13
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_59 :
    b6r1_01aababaa_odBoxOk 13
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_60 :
    b6r1_01aababaa_odBoxOk 13
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_61 :
    b6r1_01aababaa_odBoxOk 13
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_62 :
    b6r1_01aababaa_odBoxOk 13
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_63 :
    b6r1_01aababaa_odBoxOk 13
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_64 :
    b6r1_01aababaa_odBoxOk 13
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_65 :
    b6r1_01aababaa_odBoxOk 13
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_66 :
    b6r1_01aababaa_odBoxOk 13
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od13_67 :
    b6r1_01aababaa_odBoxOk 13
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 13
      48 1 14 1 b6r1_01aababaa_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od13_67 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od14_0 :
    b6r1_01aababaa_odBoxOk 14
      ⟨60, 61, 4, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_1 :
    b6r1_01aababaa_odBoxOk 14
      ⟨61, 62, 4, 33, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_2 :
    b6r1_01aababaa_odBoxOk 14
      ⟨62, 63, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_3 :
    b6r1_01aababaa_odBoxOk 14
      ⟨63, 64, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_4 :
    b6r1_01aababaa_odBoxOk 14
      ⟨64, 65, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_5 :
    b6r1_01aababaa_odBoxOk 14
      ⟨65, 66, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_6 :
    b6r1_01aababaa_odBoxOk 14
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_7 :
    b6r1_01aababaa_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_8 :
    b6r1_01aababaa_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_9 :
    b6r1_01aababaa_odBoxOk 14
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_10 :
    b6r1_01aababaa_odBoxOk 14
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_11 :
    b6r1_01aababaa_odBoxOk 14
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_12 :
    b6r1_01aababaa_odBoxOk 14
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_13 :
    b6r1_01aababaa_odBoxOk 14
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_14 :
    b6r1_01aababaa_odBoxOk 14
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_15 :
    b6r1_01aababaa_odBoxOk 14
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_16 :
    b6r1_01aababaa_odBoxOk 14
      ⟨76, 77, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_17 :
    b6r1_01aababaa_odBoxOk 14
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_18 :
    b6r1_01aababaa_odBoxOk 14
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_19 :
    b6r1_01aababaa_odBoxOk 14
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_20 :
    b6r1_01aababaa_odBoxOk 14
      ⟨40, 41, 2, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_21 :
    b6r1_01aababaa_odBoxOk 14
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_22 :
    b6r1_01aababaa_odBoxOk 14
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_23 :
    b6r1_01aababaa_odBoxOk 14
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_24 :
    b6r1_01aababaa_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_25 :
    b6r1_01aababaa_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_26 :
    b6r1_01aababaa_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_27 :
    b6r1_01aababaa_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_28 :
    b6r1_01aababaa_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_29 :
    b6r1_01aababaa_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_30 :
    b6r1_01aababaa_odBoxOk 14
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_31 :
    b6r1_01aababaa_odBoxOk 14
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_32 :
    b6r1_01aababaa_odBoxOk 14
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_33 :
    b6r1_01aababaa_odBoxOk 14
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_34 :
    b6r1_01aababaa_odBoxOk 14
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_35 :
    b6r1_01aababaa_odBoxOk 14
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_36 :
    b6r1_01aababaa_odBoxOk 14
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_37 :
    b6r1_01aababaa_odBoxOk 14
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_38 :
    b6r1_01aababaa_odBoxOk 14
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_39 :
    b6r1_01aababaa_odBoxOk 14
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_40 :
    b6r1_01aababaa_odBoxOk 14
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_41 :
    b6r1_01aababaa_odBoxOk 14
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_42 :
    b6r1_01aababaa_odBoxOk 14
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_43 :
    b6r1_01aababaa_odBoxOk 14
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_44 :
    b6r1_01aababaa_odBoxOk 14
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_45 :
    b6r1_01aababaa_odBoxOk 14
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_46 :
    b6r1_01aababaa_odBoxOk 14
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_47 :
    b6r1_01aababaa_odBoxOk 14
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_48 :
    b6r1_01aababaa_odBoxOk 14
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_49 :
    b6r1_01aababaa_odBoxOk 14
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od14_50 :
    b6r1_01aababaa_odBoxOk 14
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 14
      48 1 15 1 b6r1_01aababaa_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od14_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od15_0 :
    b6r1_01aababaa_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_1 :
    b6r1_01aababaa_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_2 :
    b6r1_01aababaa_odBoxOk 15
      ⟨66, 67, 4, 32, 13, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_3 :
    b6r1_01aababaa_odBoxOk 15
      ⟨67, 68, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_4 :
    b6r1_01aababaa_odBoxOk 15
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_5 :
    b6r1_01aababaa_odBoxOk 15
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_6 :
    b6r1_01aababaa_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_7 :
    b6r1_01aababaa_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_8 :
    b6r1_01aababaa_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_9 :
    b6r1_01aababaa_odBoxOk 15
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_10 :
    b6r1_01aababaa_odBoxOk 15
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_11 :
    b6r1_01aababaa_odBoxOk 15
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_12 :
    b6r1_01aababaa_odBoxOk 15
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_13 :
    b6r1_01aababaa_odBoxOk 15
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_14 :
    b6r1_01aababaa_odBoxOk 15
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_15 :
    b6r1_01aababaa_odBoxOk 15
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_16 :
    b6r1_01aababaa_odBoxOk 15
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_17 :
    b6r1_01aababaa_odBoxOk 15
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_18 :
    b6r1_01aababaa_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_19 :
    b6r1_01aababaa_odBoxOk 15
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_20 :
    b6r1_01aababaa_odBoxOk 15
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_21 :
    b6r1_01aababaa_odBoxOk 15
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_22 :
    b6r1_01aababaa_odBoxOk 15
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_23 :
    b6r1_01aababaa_odBoxOk 15
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_24 :
    b6r1_01aababaa_odBoxOk 15
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_25 :
    b6r1_01aababaa_odBoxOk 15
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_26 :
    b6r1_01aababaa_odBoxOk 15
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_27 :
    b6r1_01aababaa_odBoxOk 15
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_28 :
    b6r1_01aababaa_odBoxOk 15
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_29 :
    b6r1_01aababaa_odBoxOk 15
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_30 :
    b6r1_01aababaa_odBoxOk 15
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_31 :
    b6r1_01aababaa_odBoxOk 15
      ⟨111, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_32 :
    b6r1_01aababaa_odBoxOk 15
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_33 :
    b6r1_01aababaa_odBoxOk 15
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_34 :
    b6r1_01aababaa_odBoxOk 15
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_35 :
    b6r1_01aababaa_odBoxOk 15
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_36 :
    b6r1_01aababaa_odBoxOk 15
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_37 :
    b6r1_01aababaa_odBoxOk 15
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_38 :
    b6r1_01aababaa_odBoxOk 15
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_39 :
    b6r1_01aababaa_odBoxOk 15
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_40 :
    b6r1_01aababaa_odBoxOk 15
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_41 :
    b6r1_01aababaa_odBoxOk 15
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_42 :
    b6r1_01aababaa_odBoxOk 15
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_43 :
    b6r1_01aababaa_odBoxOk 15
      ⟨135, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_44 :
    b6r1_01aababaa_odBoxOk 15
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_45 :
    b6r1_01aababaa_odBoxOk 15
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_46 :
    b6r1_01aababaa_odBoxOk 15
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_47 :
    b6r1_01aababaa_odBoxOk 15
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_48 :
    b6r1_01aababaa_odBoxOk 15
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_49 :
    b6r1_01aababaa_odBoxOk 15
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_50 :
    b6r1_01aababaa_odBoxOk 15
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_51 :
    b6r1_01aababaa_odBoxOk 15
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_52 :
    b6r1_01aababaa_odBoxOk 15
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_53 :
    b6r1_01aababaa_odBoxOk 15
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_54 :
    b6r1_01aababaa_odBoxOk 15
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_55 :
    b6r1_01aababaa_odBoxOk 15
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_56 :
    b6r1_01aababaa_odBoxOk 15
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_57 :
    b6r1_01aababaa_odBoxOk 15
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_58 :
    b6r1_01aababaa_odBoxOk 15
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od15_59 :
    b6r1_01aababaa_odBoxOk 15
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 15
      48 1 16 1 b6r1_01aababaa_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od15_59 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_01aababaa_od16_0 :
    b6r1_01aababaa_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_1 :
    b6r1_01aababaa_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_2 :
    b6r1_01aababaa_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_3 :
    b6r1_01aababaa_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_4 :
    b6r1_01aababaa_odBoxOk 16
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_5 :
    b6r1_01aababaa_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_6 :
    b6r1_01aababaa_odBoxOk 16
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_7 :
    b6r1_01aababaa_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_8 :
    b6r1_01aababaa_odBoxOk 16
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_9 :
    b6r1_01aababaa_odBoxOk 16
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_10 :
    b6r1_01aababaa_odBoxOk 16
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_11 :
    b6r1_01aababaa_odBoxOk 16
      ⟨79, 80, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_12 :
    b6r1_01aababaa_odBoxOk 16
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_13 :
    b6r1_01aababaa_odBoxOk 16
      ⟨81, 82, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_14 :
    b6r1_01aababaa_odBoxOk 16
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_15 :
    b6r1_01aababaa_odBoxOk 16
      ⟨83, 84, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_16 :
    b6r1_01aababaa_odBoxOk 16
      ⟨42, 43, 2, 27, 17, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_17 :
    b6r1_01aababaa_odBoxOk 16
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_18 :
    b6r1_01aababaa_odBoxOk 16
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_19 :
    b6r1_01aababaa_odBoxOk 16
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_20 :
    b6r1_01aababaa_odBoxOk 16
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_21 :
    b6r1_01aababaa_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_22 :
    b6r1_01aababaa_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_23 :
    b6r1_01aababaa_odBoxOk 16
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_24 :
    b6r1_01aababaa_odBoxOk 16
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_25 :
    b6r1_01aababaa_odBoxOk 16
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_26 :
    b6r1_01aababaa_odBoxOk 16
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_27 :
    b6r1_01aababaa_odBoxOk 16
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_28 :
    b6r1_01aababaa_odBoxOk 16
      ⟨27, 28, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_29 :
    b6r1_01aababaa_odBoxOk 16
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_30 :
    b6r1_01aababaa_odBoxOk 16
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_31 :
    b6r1_01aababaa_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_32 :
    b6r1_01aababaa_odBoxOk 16
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_33 :
    b6r1_01aababaa_odBoxOk 16
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_34 :
    b6r1_01aababaa_odBoxOk 16
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_35 :
    b6r1_01aababaa_odBoxOk 16
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_36 :
    b6r1_01aababaa_odBoxOk 16
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_37 :
    b6r1_01aababaa_odBoxOk 16
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_38 :
    b6r1_01aababaa_odBoxOk 16
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_39 :
    b6r1_01aababaa_odBoxOk 16
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_40 :
    b6r1_01aababaa_odBoxOk 16
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_41 :
    b6r1_01aababaa_odBoxOk 16
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_42 :
    b6r1_01aababaa_odBoxOk 16
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_43 :
    b6r1_01aababaa_odBoxOk 16
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_44 :
    b6r1_01aababaa_odBoxOk 16
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od16_45 :
    b6r1_01aababaa_odBoxOk 16
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_01aababaa_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 16
      48 1 17 1 b6r1_01aababaa_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od16_45 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
