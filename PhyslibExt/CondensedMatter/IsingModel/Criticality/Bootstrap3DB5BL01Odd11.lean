/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL01Core

/-!
# Mixed Odd Chunk 11 for `[0.517,0.5177]x[1.384437,1.385375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `b5bl_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_01_od11_0 :
    b5bl_01_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_1 :
    b5bl_01_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_2 :
    b5bl_01_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_3 :
    b5bl_01_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_4 :
    b5bl_01_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_5 :
    b5bl_01_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_6 :
    b5bl_01_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_7 :
    b5bl_01_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_8 :
    b5bl_01_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_9 :
    b5bl_01_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_10 :
    b5bl_01_odBoxOk 11
      ⟨53, 54, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_11 :
    b5bl_01_odBoxOk 11
      ⟨54, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_12 :
    b5bl_01_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_13 :
    b5bl_01_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_14 :
    b5bl_01_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_15 :
    b5bl_01_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_16 :
    b5bl_01_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_17 :
    b5bl_01_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_18 :
    b5bl_01_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_19 :
    b5bl_01_odBoxOk 11
      ⟨62, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_20 :
    b5bl_01_odBoxOk 11
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_21 :
    b5bl_01_odBoxOk 11
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_22 :
    b5bl_01_odBoxOk 11
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_23 :
    b5bl_01_odBoxOk 11
      ⟨69, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_24 :
    b5bl_01_odBoxOk 11
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_25 :
    b5bl_01_odBoxOk 11
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_26 :
    b5bl_01_odBoxOk 11
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_27 :
    b5bl_01_odBoxOk 11
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_28 :
    b5bl_01_odBoxOk 11
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_29 :
    b5bl_01_odBoxOk 11
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_30 :
    b5bl_01_odBoxOk 11
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_31 :
    b5bl_01_odBoxOk 11
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_32 :
    b5bl_01_odBoxOk 11
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_33 :
    b5bl_01_odBoxOk 11
      ⟨89, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_34 :
    b5bl_01_odBoxOk 11
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_35 :
    b5bl_01_odBoxOk 11
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_36 :
    b5bl_01_odBoxOk 11
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_37 :
    b5bl_01_odBoxOk 11
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_38 :
    b5bl_01_odBoxOk 11
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_39 :
    b5bl_01_odBoxOk 11
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_40 :
    b5bl_01_odBoxOk 11
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_41 :
    b5bl_01_odBoxOk 11
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_42 :
    b5bl_01_odBoxOk 11
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_43 :
    b5bl_01_odBoxOk 11
      ⟨129, 137, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_44 :
    b5bl_01_odBoxOk 11
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_45 :
    b5bl_01_odBoxOk 11
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_46 :
    b5bl_01_odBoxOk 11
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_47 :
    b5bl_01_odBoxOk 11
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_48 :
    b5bl_01_odBoxOk 11
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_49 :
    b5bl_01_odBoxOk 11
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od11_50 :
    b5bl_01_odBoxOk 11
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_01_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_01_pPos b5bl_01_pNeg b5bl_01_pPosCol b5bl_01_pNegCol
      41360 41416 110755 110830 80000 11
      48 1 12 1 b5bl_01_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od11_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bl_01_od12_0 :
    b5bl_01_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_1 :
    b5bl_01_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_2 :
    b5bl_01_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_3 :
    b5bl_01_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_4 :
    b5bl_01_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_5 :
    b5bl_01_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_6 :
    b5bl_01_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_7 :
    b5bl_01_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_8 :
    b5bl_01_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_9 :
    b5bl_01_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_10 :
    b5bl_01_odBoxOk 12
      ⟨114, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_11 :
    b5bl_01_odBoxOk 12
      ⟨115, 117, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_12 :
    b5bl_01_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_13 :
    b5bl_01_odBoxOk 12
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_14 :
    b5bl_01_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_15 :
    b5bl_01_odBoxOk 12
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_16 :
    b5bl_01_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_17 :
    b5bl_01_odBoxOk 12
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_18 :
    b5bl_01_odBoxOk 12
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_19 :
    b5bl_01_odBoxOk 12
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_20 :
    b5bl_01_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_21 :
    b5bl_01_odBoxOk 12
      ⟨135, 137, 8, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_22 :
    b5bl_01_odBoxOk 12
      ⟨137, 139, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_23 :
    b5bl_01_odBoxOk 12
      ⟨139, 143, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_24 :
    b5bl_01_odBoxOk 12
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_25 :
    b5bl_01_odBoxOk 12
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_26 :
    b5bl_01_odBoxOk 12
      ⟨151, 155, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_27 :
    b5bl_01_odBoxOk 12
      ⟨155, 159, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_28 :
    b5bl_01_odBoxOk 12
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_29 :
    b5bl_01_odBoxOk 12
      ⟨163, 167, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_30 :
    b5bl_01_odBoxOk 12
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_31 :
    b5bl_01_odBoxOk 12
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_32 :
    b5bl_01_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_33 :
    b5bl_01_odBoxOk 12
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_34 :
    b5bl_01_odBoxOk 12
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_35 :
    b5bl_01_odBoxOk 12
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_36 :
    b5bl_01_odBoxOk 12
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_37 :
    b5bl_01_odBoxOk 12
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_38 :
    b5bl_01_odBoxOk 12
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_39 :
    b5bl_01_odBoxOk 12
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_40 :
    b5bl_01_odBoxOk 12
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_41 :
    b5bl_01_odBoxOk 12
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_42 :
    b5bl_01_odBoxOk 12
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_43 :
    b5bl_01_odBoxOk 12
      ⟨219, 223, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_44 :
    b5bl_01_odBoxOk 12
      ⟨223, 231, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_45 :
    b5bl_01_odBoxOk 12
      ⟨231, 239, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_46 :
    b5bl_01_odBoxOk 12
      ⟨239, 247, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_47 :
    b5bl_01_odBoxOk 12
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_48 :
    b5bl_01_odBoxOk 12
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_49 :
    b5bl_01_odBoxOk 12
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_50 :
    b5bl_01_odBoxOk 12
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_51 :
    b5bl_01_odBoxOk 12
      ⟨279, 287, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_52 :
    b5bl_01_odBoxOk 12
      ⟨287, 295, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_53 :
    b5bl_01_odBoxOk 12
      ⟨295, 303, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_54 :
    b5bl_01_odBoxOk 12
      ⟨303, 311, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_55 :
    b5bl_01_odBoxOk 12
      ⟨311, 319, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_56 :
    b5bl_01_odBoxOk 12
      ⟨319, 327, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_57 :
    b5bl_01_odBoxOk 12
      ⟨327, 335, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_58 :
    b5bl_01_odBoxOk 12
      ⟨335, 343, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_59 :
    b5bl_01_odBoxOk 12
      ⟨343, 351, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_60 :
    b5bl_01_odBoxOk 12
      ⟨351, 359, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_61 :
    b5bl_01_odBoxOk 12
      ⟨359, 367, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_62 :
    b5bl_01_odBoxOk 12
      ⟨367, 383, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od12_63 :
    b5bl_01_odBoxOk 12
      ⟨383, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_01_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_01_pPos b5bl_01_pNeg b5bl_01_pPosCol b5bl_01_pNegCol
      41360 41416 110755 110830 80000 12
      48 1 13 1 b5bl_01_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od12_63 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
