/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Core

/-!
# Mixed Odd Chunk 11 for `[0.5177,0.5184]x[1.37925,1.380667]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `b5ar_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_03_od11_0 :
    b5ar_03_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_1 :
    b5ar_03_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_2 :
    b5ar_03_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_3 :
    b5ar_03_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_4 :
    b5ar_03_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_5 :
    b5ar_03_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_6 :
    b5ar_03_odBoxOk 11
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_7 :
    b5ar_03_odBoxOk 11
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_8 :
    b5ar_03_odBoxOk 11
      ⟨52, 53, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_9 :
    b5ar_03_odBoxOk 11
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_10 :
    b5ar_03_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_11 :
    b5ar_03_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_12 :
    b5ar_03_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_13 :
    b5ar_03_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_14 :
    b5ar_03_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_15 :
    b5ar_03_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_16 :
    b5ar_03_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_17 :
    b5ar_03_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_18 :
    b5ar_03_odBoxOk 11
      ⟨31, 32, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_19 :
    b5ar_03_odBoxOk 11
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_20 :
    b5ar_03_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_21 :
    b5ar_03_odBoxOk 11
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_22 :
    b5ar_03_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_23 :
    b5ar_03_odBoxOk 11
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_24 :
    b5ar_03_odBoxOk 11
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_25 :
    b5ar_03_odBoxOk 11
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_26 :
    b5ar_03_odBoxOk 11
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_27 :
    b5ar_03_odBoxOk 11
      ⟨20, 21, 1, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_28 :
    b5ar_03_odBoxOk 11
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_29 :
    b5ar_03_odBoxOk 11
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_30 :
    b5ar_03_odBoxOk 11
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_31 :
    b5ar_03_odBoxOk 11
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_32 :
    b5ar_03_odBoxOk 11
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_33 :
    b5ar_03_odBoxOk 11
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_34 :
    b5ar_03_odBoxOk 11
      ⟨27, 29, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_35 :
    b5ar_03_odBoxOk 11
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_36 :
    b5ar_03_odBoxOk 11
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_37 :
    b5ar_03_odBoxOk 11
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_38 :
    b5ar_03_odBoxOk 11
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_39 :
    b5ar_03_odBoxOk 11
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_40 :
    b5ar_03_odBoxOk 11
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_41 :
    b5ar_03_odBoxOk 11
      ⟨41, 45, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od11_42 :
    b5ar_03_odBoxOk 11
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5ar_03_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 11
      48 1 12 1 b5ar_03_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od11_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5ar_03_od12_0 :
    b5ar_03_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_1 :
    b5ar_03_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_2 :
    b5ar_03_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_3 :
    b5ar_03_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_4 :
    b5ar_03_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_5 :
    b5ar_03_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_6 :
    b5ar_03_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_7 :
    b5ar_03_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_8 :
    b5ar_03_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_9 :
    b5ar_03_odBoxOk 12
      ⟨113, 115, 8, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_10 :
    b5ar_03_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_11 :
    b5ar_03_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_12 :
    b5ar_03_odBoxOk 12
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_13 :
    b5ar_03_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_14 :
    b5ar_03_odBoxOk 12
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_15 :
    b5ar_03_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_16 :
    b5ar_03_odBoxOk 12
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_17 :
    b5ar_03_odBoxOk 12
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_18 :
    b5ar_03_odBoxOk 12
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_19 :
    b5ar_03_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_20 :
    b5ar_03_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_21 :
    b5ar_03_odBoxOk 12
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_22 :
    b5ar_03_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_23 :
    b5ar_03_odBoxOk 12
      ⟨141, 145, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_24 :
    b5ar_03_odBoxOk 12
      ⟨145, 149, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_25 :
    b5ar_03_odBoxOk 12
      ⟨149, 153, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_26 :
    b5ar_03_odBoxOk 12
      ⟨153, 157, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_27 :
    b5ar_03_odBoxOk 12
      ⟨157, 161, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_28 :
    b5ar_03_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_29 :
    b5ar_03_odBoxOk 12
      ⟨165, 169, 8, 28, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_30 :
    b5ar_03_odBoxOk 12
      ⟨169, 173, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_31 :
    b5ar_03_odBoxOk 12
      ⟨173, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_32 :
    b5ar_03_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_33 :
    b5ar_03_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_34 :
    b5ar_03_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_35 :
    b5ar_03_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_36 :
    b5ar_03_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_37 :
    b5ar_03_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_38 :
    b5ar_03_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_39 :
    b5ar_03_odBoxOk 12
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_40 :
    b5ar_03_odBoxOk 12
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_41 :
    b5ar_03_odBoxOk 12
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_42 :
    b5ar_03_odBoxOk 12
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_43 :
    b5ar_03_odBoxOk 12
      ⟨221, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_44 :
    b5ar_03_odBoxOk 12
      ⟨225, 229, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_45 :
    b5ar_03_odBoxOk 12
      ⟨229, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_46 :
    b5ar_03_odBoxOk 12
      ⟨233, 241, 8, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_47 :
    b5ar_03_odBoxOk 12
      ⟨241, 249, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_48 :
    b5ar_03_odBoxOk 12
      ⟨249, 257, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_49 :
    b5ar_03_odBoxOk 12
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_50 :
    b5ar_03_odBoxOk 12
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_51 :
    b5ar_03_odBoxOk 12
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_52 :
    b5ar_03_odBoxOk 12
      ⟨281, 289, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_53 :
    b5ar_03_odBoxOk 12
      ⟨289, 297, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_54 :
    b5ar_03_odBoxOk 12
      ⟨297, 305, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_55 :
    b5ar_03_odBoxOk 12
      ⟨305, 313, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_56 :
    b5ar_03_odBoxOk 12
      ⟨313, 321, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_57 :
    b5ar_03_odBoxOk 12
      ⟨321, 329, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_58 :
    b5ar_03_odBoxOk 12
      ⟨329, 337, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_59 :
    b5ar_03_odBoxOk 12
      ⟨337, 345, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_60 :
    b5ar_03_odBoxOk 12
      ⟨345, 353, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_61 :
    b5ar_03_odBoxOk 12
      ⟨353, 361, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_62 :
    b5ar_03_odBoxOk 12
      ⟨361, 369, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od12_63 :
    b5ar_03_odBoxOk 12
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5ar_03_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 12
      48 1 13 1 b5ar_03_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od12_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
