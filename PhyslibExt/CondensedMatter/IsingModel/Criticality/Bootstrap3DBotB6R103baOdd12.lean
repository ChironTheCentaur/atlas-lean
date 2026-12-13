/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103baCore

/-!
# Mixed Odd Chunk 12 for `[0.51805,0.518225]x[1.397,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..13]` for `b6r1_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03ba_od12_0 :
    b6r1_03ba_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_1 :
    b6r1_03ba_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_2 :
    b6r1_03ba_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_3 :
    b6r1_03ba_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_4 :
    b6r1_03ba_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_5 :
    b6r1_03ba_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_6 :
    b6r1_03ba_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_7 :
    b6r1_03ba_odBoxOk 12
      ⟨111, 112, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_8 :
    b6r1_03ba_odBoxOk 12
      ⟨112, 113, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_9 :
    b6r1_03ba_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_10 :
    b6r1_03ba_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_11 :
    b6r1_03ba_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_12 :
    b6r1_03ba_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_13 :
    b6r1_03ba_odBoxOk 12
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_14 :
    b6r1_03ba_odBoxOk 12
      ⟨118, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_15 :
    b6r1_03ba_odBoxOk 12
      ⟨119, 120, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_16 :
    b6r1_03ba_odBoxOk 12
      ⟨120, 121, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_17 :
    b6r1_03ba_odBoxOk 12
      ⟨121, 122, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_18 :
    b6r1_03ba_odBoxOk 12
      ⟨122, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_19 :
    b6r1_03ba_odBoxOk 12
      ⟨123, 124, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_20 :
    b6r1_03ba_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_21 :
    b6r1_03ba_odBoxOk 12
      ⟨125, 127, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_22 :
    b6r1_03ba_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_23 :
    b6r1_03ba_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_24 :
    b6r1_03ba_odBoxOk 12
      ⟨131, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_25 :
    b6r1_03ba_odBoxOk 12
      ⟨133, 135, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_26 :
    b6r1_03ba_odBoxOk 12
      ⟨135, 137, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_27 :
    b6r1_03ba_odBoxOk 12
      ⟨137, 139, 8, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_28 :
    b6r1_03ba_odBoxOk 12
      ⟨139, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_29 :
    b6r1_03ba_odBoxOk 12
      ⟨141, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_30 :
    b6r1_03ba_odBoxOk 12
      ⟨143, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_31 :
    b6r1_03ba_odBoxOk 12
      ⟨145, 147, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_32 :
    b6r1_03ba_odBoxOk 12
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_33 :
    b6r1_03ba_odBoxOk 12
      ⟨149, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_34 :
    b6r1_03ba_odBoxOk 12
      ⟨151, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_35 :
    b6r1_03ba_odBoxOk 12
      ⟨153, 157, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_36 :
    b6r1_03ba_odBoxOk 12
      ⟨157, 161, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_37 :
    b6r1_03ba_odBoxOk 12
      ⟨161, 165, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_38 :
    b6r1_03ba_odBoxOk 12
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_39 :
    b6r1_03ba_odBoxOk 12
      ⟨169, 173, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_40 :
    b6r1_03ba_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_41 :
    b6r1_03ba_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_42 :
    b6r1_03ba_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_43 :
    b6r1_03ba_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_44 :
    b6r1_03ba_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_45 :
    b6r1_03ba_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_46 :
    b6r1_03ba_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_47 :
    b6r1_03ba_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_48 :
    b6r1_03ba_odBoxOk 12
      ⟨205, 213, 8, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_49 :
    b6r1_03ba_odBoxOk 12
      ⟨213, 221, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_50 :
    b6r1_03ba_odBoxOk 12
      ⟨221, 229, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_51 :
    b6r1_03ba_odBoxOk 12
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_52 :
    b6r1_03ba_odBoxOk 12
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_53 :
    b6r1_03ba_odBoxOk 12
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_54 :
    b6r1_03ba_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_55 :
    b6r1_03ba_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_56 :
    b6r1_03ba_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_57 :
    b6r1_03ba_odBoxOk 12
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_58 :
    b6r1_03ba_odBoxOk 12
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_59 :
    b6r1_03ba_odBoxOk 12
      ⟨293, 301, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_60 :
    b6r1_03ba_odBoxOk 12
      ⟨301, 309, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_61 :
    b6r1_03ba_odBoxOk 12
      ⟨309, 317, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_62 :
    b6r1_03ba_odBoxOk 12
      ⟨317, 325, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_63 :
    b6r1_03ba_odBoxOk 12
      ⟨325, 341, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_64 :
    b6r1_03ba_odBoxOk 12
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_65 :
    b6r1_03ba_odBoxOk 12
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od12_66 :
    b6r1_03ba_odBoxOk 12
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_03ba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03ba_pPos b6r1_03ba_pNeg b6r1_03ba_pPosCol b6r1_03ba_pNegCol
      20722 20729 55880 55900 40000 12
      48 1 13 1 b6r1_03ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od12_66 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r1_03ba_od13_0 :
    b6r1_03ba_odBoxOk 13
      ⟨112, 113, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_1 :
    b6r1_03ba_odBoxOk 13
      ⟨113, 114, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_2 :
    b6r1_03ba_odBoxOk 13
      ⟨114, 115, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_3 :
    b6r1_03ba_odBoxOk 13
      ⟨115, 116, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_4 :
    b6r1_03ba_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_5 :
    b6r1_03ba_odBoxOk 13
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_6 :
    b6r1_03ba_odBoxOk 13
      ⟨118, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_7 :
    b6r1_03ba_odBoxOk 13
      ⟨119, 120, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_8 :
    b6r1_03ba_odBoxOk 13
      ⟨60, 61, 4, 33, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_9 :
    b6r1_03ba_odBoxOk 13
      ⟨61, 62, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_10 :
    b6r1_03ba_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_11 :
    b6r1_03ba_odBoxOk 13
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_12 :
    b6r1_03ba_odBoxOk 13
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_13 :
    b6r1_03ba_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_14 :
    b6r1_03ba_odBoxOk 13
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_15 :
    b6r1_03ba_odBoxOk 13
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_16 :
    b6r1_03ba_odBoxOk 13
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_17 :
    b6r1_03ba_odBoxOk 13
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_18 :
    b6r1_03ba_odBoxOk 13
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_19 :
    b6r1_03ba_odBoxOk 13
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_20 :
    b6r1_03ba_odBoxOk 13
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_21 :
    b6r1_03ba_odBoxOk 13
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_22 :
    b6r1_03ba_odBoxOk 13
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_23 :
    b6r1_03ba_odBoxOk 13
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_24 :
    b6r1_03ba_odBoxOk 13
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_25 :
    b6r1_03ba_odBoxOk 13
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_26 :
    b6r1_03ba_odBoxOk 13
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_27 :
    b6r1_03ba_odBoxOk 13
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_28 :
    b6r1_03ba_odBoxOk 13
      ⟨42, 43, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_29 :
    b6r1_03ba_odBoxOk 13
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_30 :
    b6r1_03ba_odBoxOk 13
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_31 :
    b6r1_03ba_odBoxOk 13
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_32 :
    b6r1_03ba_odBoxOk 13
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_33 :
    b6r1_03ba_odBoxOk 13
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_34 :
    b6r1_03ba_odBoxOk 13
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_35 :
    b6r1_03ba_odBoxOk 13
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_36 :
    b6r1_03ba_odBoxOk 13
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_37 :
    b6r1_03ba_odBoxOk 13
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_38 :
    b6r1_03ba_odBoxOk 13
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_39 :
    b6r1_03ba_odBoxOk 13
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_40 :
    b6r1_03ba_odBoxOk 13
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_41 :
    b6r1_03ba_odBoxOk 13
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_42 :
    b6r1_03ba_odBoxOk 13
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_43 :
    b6r1_03ba_odBoxOk 13
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_44 :
    b6r1_03ba_odBoxOk 13
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_45 :
    b6r1_03ba_odBoxOk 13
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_46 :
    b6r1_03ba_odBoxOk 13
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_47 :
    b6r1_03ba_odBoxOk 13
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_48 :
    b6r1_03ba_odBoxOk 13
      ⟨62, 63, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_49 :
    b6r1_03ba_odBoxOk 13
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_50 :
    b6r1_03ba_odBoxOk 13
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_51 :
    b6r1_03ba_odBoxOk 13
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_52 :
    b6r1_03ba_odBoxOk 13
      ⟨66, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_53 :
    b6r1_03ba_odBoxOk 13
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_54 :
    b6r1_03ba_odBoxOk 13
      ⟨34, 35, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_55 :
    b6r1_03ba_odBoxOk 13
      ⟨35, 36, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_56 :
    b6r1_03ba_odBoxOk 13
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_57 :
    b6r1_03ba_odBoxOk 13
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_58 :
    b6r1_03ba_odBoxOk 13
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_59 :
    b6r1_03ba_odBoxOk 13
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_60 :
    b6r1_03ba_odBoxOk 13
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_61 :
    b6r1_03ba_odBoxOk 13
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_62 :
    b6r1_03ba_odBoxOk 13
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_63 :
    b6r1_03ba_odBoxOk 13
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_64 :
    b6r1_03ba_odBoxOk 13
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_65 :
    b6r1_03ba_odBoxOk 13
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_66 :
    b6r1_03ba_odBoxOk 13
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03ba_od13_67 :
    b6r1_03ba_odBoxOk 13
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r1_03ba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03ba_pPos b6r1_03ba_pNeg b6r1_03ba_pPosCol b6r1_03ba_pNegCol
      20722 20729 55880 55900 40000 13
      48 1 14 1 b6r1_03ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03ba_od13_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
