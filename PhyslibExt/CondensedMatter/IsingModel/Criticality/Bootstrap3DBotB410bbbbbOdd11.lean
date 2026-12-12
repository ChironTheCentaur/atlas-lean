/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 11 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od11_0 :
    b4_10bbbbb_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_1 :
    b4_10bbbbb_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_2 :
    b4_10bbbbb_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_3 :
    b4_10bbbbb_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_4 :
    b4_10bbbbb_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_5 :
    b4_10bbbbb_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_6 :
    b4_10bbbbb_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_7 :
    b4_10bbbbb_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_8 :
    b4_10bbbbb_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_9 :
    b4_10bbbbb_odBoxOk 11
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_10 :
    b4_10bbbbb_odBoxOk 11
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_11 :
    b4_10bbbbb_odBoxOk 11
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_12 :
    b4_10bbbbb_odBoxOk 11
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_13 :
    b4_10bbbbb_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_14 :
    b4_10bbbbb_odBoxOk 11
      ⟨55, 56, 4, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_15 :
    b4_10bbbbb_odBoxOk 11
      ⟨56, 57, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_16 :
    b4_10bbbbb_odBoxOk 11
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_17 :
    b4_10bbbbb_odBoxOk 11
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_18 :
    b4_10bbbbb_odBoxOk 11
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_19 :
    b4_10bbbbb_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_20 :
    b4_10bbbbb_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_21 :
    b4_10bbbbb_odBoxOk 11
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_22 :
    b4_10bbbbb_odBoxOk 11
      ⟨63, 64, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_23 :
    b4_10bbbbb_odBoxOk 11
      ⟨32, 33, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_24 :
    b4_10bbbbb_odBoxOk 11
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_25 :
    b4_10bbbbb_odBoxOk 11
      ⟨34, 35, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_26 :
    b4_10bbbbb_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_27 :
    b4_10bbbbb_odBoxOk 11
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_28 :
    b4_10bbbbb_odBoxOk 11
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_29 :
    b4_10bbbbb_odBoxOk 11
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_30 :
    b4_10bbbbb_odBoxOk 11
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_31 :
    b4_10bbbbb_odBoxOk 11
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_32 :
    b4_10bbbbb_odBoxOk 11
      ⟨41, 43, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_33 :
    b4_10bbbbb_odBoxOk 11
      ⟨43, 45, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_34 :
    b4_10bbbbb_odBoxOk 11
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_35 :
    b4_10bbbbb_odBoxOk 11
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_36 :
    b4_10bbbbb_odBoxOk 11
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_37 :
    b4_10bbbbb_odBoxOk 11
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_38 :
    b4_10bbbbb_odBoxOk 11
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_39 :
    b4_10bbbbb_odBoxOk 11
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_40 :
    b4_10bbbbb_odBoxOk 11
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_41 :
    b4_10bbbbb_odBoxOk 11
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_42 :
    b4_10bbbbb_odBoxOk 11
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_43 :
    b4_10bbbbb_odBoxOk 11
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_44 :
    b4_10bbbbb_odBoxOk 11
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_45 :
    b4_10bbbbb_odBoxOk 11
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_46 :
    b4_10bbbbb_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_47 :
    b4_10bbbbb_odBoxOk 11
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_48 :
    b4_10bbbbb_odBoxOk 11
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_49 :
    b4_10bbbbb_odBoxOk 11
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od11_50 :
    b4_10bbbbb_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 11
      48 1 12 1 b4_10bbbbb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od11_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbbbb_od12_0 :
    b4_10bbbbb_odBoxOk 12
      ⟨104, 105, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_1 :
    b4_10bbbbb_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_2 :
    b4_10bbbbb_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_3 :
    b4_10bbbbb_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_4 :
    b4_10bbbbb_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_5 :
    b4_10bbbbb_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_6 :
    b4_10bbbbb_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_7 :
    b4_10bbbbb_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_8 :
    b4_10bbbbb_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_9 :
    b4_10bbbbb_odBoxOk 12
      ⟨113, 115, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_10 :
    b4_10bbbbb_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_11 :
    b4_10bbbbb_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_12 :
    b4_10bbbbb_odBoxOk 12
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_13 :
    b4_10bbbbb_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_14 :
    b4_10bbbbb_odBoxOk 12
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_15 :
    b4_10bbbbb_odBoxOk 12
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_16 :
    b4_10bbbbb_odBoxOk 12
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_17 :
    b4_10bbbbb_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_18 :
    b4_10bbbbb_odBoxOk 12
      ⟨131, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_19 :
    b4_10bbbbb_odBoxOk 12
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_20 :
    b4_10bbbbb_odBoxOk 12
      ⟨135, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_21 :
    b4_10bbbbb_odBoxOk 12
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_22 :
    b4_10bbbbb_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_23 :
    b4_10bbbbb_odBoxOk 12
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_24 :
    b4_10bbbbb_odBoxOk 12
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_25 :
    b4_10bbbbb_odBoxOk 12
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_26 :
    b4_10bbbbb_odBoxOk 12
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_27 :
    b4_10bbbbb_odBoxOk 12
      ⟨149, 153, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_28 :
    b4_10bbbbb_odBoxOk 12
      ⟨153, 157, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_29 :
    b4_10bbbbb_odBoxOk 12
      ⟨157, 161, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_30 :
    b4_10bbbbb_odBoxOk 12
      ⟨161, 165, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_31 :
    b4_10bbbbb_odBoxOk 12
      ⟨165, 169, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_32 :
    b4_10bbbbb_odBoxOk 12
      ⟨169, 173, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_33 :
    b4_10bbbbb_odBoxOk 12
      ⟨173, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_34 :
    b4_10bbbbb_odBoxOk 12
      ⟨177, 181, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_35 :
    b4_10bbbbb_odBoxOk 12
      ⟨181, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_36 :
    b4_10bbbbb_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_37 :
    b4_10bbbbb_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_38 :
    b4_10bbbbb_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_39 :
    b4_10bbbbb_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_40 :
    b4_10bbbbb_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_41 :
    b4_10bbbbb_odBoxOk 12
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_42 :
    b4_10bbbbb_odBoxOk 12
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_43 :
    b4_10bbbbb_odBoxOk 12
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_44 :
    b4_10bbbbb_odBoxOk 12
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_45 :
    b4_10bbbbb_odBoxOk 12
      ⟨221, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_46 :
    b4_10bbbbb_odBoxOk 12
      ⟨225, 229, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_47 :
    b4_10bbbbb_odBoxOk 12
      ⟨229, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_48 :
    b4_10bbbbb_odBoxOk 12
      ⟨233, 237, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_49 :
    b4_10bbbbb_odBoxOk 12
      ⟨237, 245, 8, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_50 :
    b4_10bbbbb_odBoxOk 12
      ⟨245, 253, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_51 :
    b4_10bbbbb_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_52 :
    b4_10bbbbb_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_53 :
    b4_10bbbbb_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_54 :
    b4_10bbbbb_odBoxOk 12
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_55 :
    b4_10bbbbb_odBoxOk 12
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_56 :
    b4_10bbbbb_odBoxOk 12
      ⟨293, 301, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_57 :
    b4_10bbbbb_odBoxOk 12
      ⟨301, 309, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_58 :
    b4_10bbbbb_odBoxOk 12
      ⟨309, 317, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_59 :
    b4_10bbbbb_odBoxOk 12
      ⟨317, 325, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_60 :
    b4_10bbbbb_odBoxOk 12
      ⟨325, 333, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_61 :
    b4_10bbbbb_odBoxOk 12
      ⟨333, 341, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_62 :
    b4_10bbbbb_odBoxOk 12
      ⟨341, 349, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_63 :
    b4_10bbbbb_odBoxOk 12
      ⟨349, 357, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_64 :
    b4_10bbbbb_odBoxOk 12
      ⟨357, 373, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od12_65 :
    b4_10bbbbb_odBoxOk 12
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbbbb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 12
      48 1 13 1 b4_10bbbbb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od12_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
