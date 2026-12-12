/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbabCore

/-!
# Mixed Odd Chunk 11 for `[0.51805,0.5184]x[1.3725,1.37375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `b4_10bbab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbab_od11_0 :
    b4_10bbab_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_1 :
    b4_10bbab_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_2 :
    b4_10bbab_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_3 :
    b4_10bbab_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_4 :
    b4_10bbab_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_5 :
    b4_10bbab_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_6 :
    b4_10bbab_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_7 :
    b4_10bbab_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_8 :
    b4_10bbab_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_9 :
    b4_10bbab_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_10 :
    b4_10bbab_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_11 :
    b4_10bbab_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_12 :
    b4_10bbab_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_13 :
    b4_10bbab_odBoxOk 11
      ⟨109, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_14 :
    b4_10bbab_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_15 :
    b4_10bbab_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_16 :
    b4_10bbab_odBoxOk 11
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_17 :
    b4_10bbab_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_18 :
    b4_10bbab_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_19 :
    b4_10bbab_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_20 :
    b4_10bbab_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_21 :
    b4_10bbab_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_22 :
    b4_10bbab_odBoxOk 11
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_23 :
    b4_10bbab_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_24 :
    b4_10bbab_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_25 :
    b4_10bbab_odBoxOk 11
      ⟨137, 141, 8, 31, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_26 :
    b4_10bbab_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_27 :
    b4_10bbab_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_28 :
    b4_10bbab_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_29 :
    b4_10bbab_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_30 :
    b4_10bbab_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_31 :
    b4_10bbab_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_32 :
    b4_10bbab_odBoxOk 11
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_33 :
    b4_10bbab_odBoxOk 11
      ⟨169, 177, 8, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_34 :
    b4_10bbab_odBoxOk 11
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_35 :
    b4_10bbab_odBoxOk 11
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_36 :
    b4_10bbab_odBoxOk 11
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_37 :
    b4_10bbab_odBoxOk 11
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_38 :
    b4_10bbab_odBoxOk 11
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_39 :
    b4_10bbab_odBoxOk 11
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_40 :
    b4_10bbab_odBoxOk 11
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_41 :
    b4_10bbab_odBoxOk 11
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_42 :
    b4_10bbab_odBoxOk 11
      ⟨241, 257, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_43 :
    b4_10bbab_odBoxOk 11
      ⟨257, 273, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_44 :
    b4_10bbab_odBoxOk 11
      ⟨273, 289, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_45 :
    b4_10bbab_odBoxOk 11
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_46 :
    b4_10bbab_odBoxOk 11
      ⟨305, 321, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_47 :
    b4_10bbab_odBoxOk 11
      ⟨321, 337, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_48 :
    b4_10bbab_odBoxOk 11
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_49 :
    b4_10bbab_odBoxOk 11
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od11_50 :
    b4_10bbab_odBoxOk 11
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbab_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 11
      48 1 12 1 b4_10bbab_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od11_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10bbab_od12_0 :
    b4_10bbab_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_1 :
    b4_10bbab_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_2 :
    b4_10bbab_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_3 :
    b4_10bbab_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_4 :
    b4_10bbab_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_5 :
    b4_10bbab_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_6 :
    b4_10bbab_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_7 :
    b4_10bbab_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_8 :
    b4_10bbab_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_9 :
    b4_10bbab_odBoxOk 12
      ⟨113, 114, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_10 :
    b4_10bbab_odBoxOk 12
      ⟨57, 58, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_11 :
    b4_10bbab_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_12 :
    b4_10bbab_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_13 :
    b4_10bbab_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_14 :
    b4_10bbab_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_15 :
    b4_10bbab_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_16 :
    b4_10bbab_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_17 :
    b4_10bbab_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_18 :
    b4_10bbab_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_19 :
    b4_10bbab_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_20 :
    b4_10bbab_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_21 :
    b4_10bbab_odBoxOk 12
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_22 :
    b4_10bbab_odBoxOk 12
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_23 :
    b4_10bbab_odBoxOk 12
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_24 :
    b4_10bbab_odBoxOk 12
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_25 :
    b4_10bbab_odBoxOk 12
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_26 :
    b4_10bbab_odBoxOk 12
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_27 :
    b4_10bbab_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_28 :
    b4_10bbab_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_29 :
    b4_10bbab_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_30 :
    b4_10bbab_odBoxOk 12
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_31 :
    b4_10bbab_odBoxOk 12
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_32 :
    b4_10bbab_odBoxOk 12
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_33 :
    b4_10bbab_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_34 :
    b4_10bbab_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_35 :
    b4_10bbab_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_36 :
    b4_10bbab_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_37 :
    b4_10bbab_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_38 :
    b4_10bbab_odBoxOk 12
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_39 :
    b4_10bbab_odBoxOk 12
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_40 :
    b4_10bbab_odBoxOk 12
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_41 :
    b4_10bbab_odBoxOk 12
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_42 :
    b4_10bbab_odBoxOk 12
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_43 :
    b4_10bbab_odBoxOk 12
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_44 :
    b4_10bbab_odBoxOk 12
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_45 :
    b4_10bbab_odBoxOk 12
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_46 :
    b4_10bbab_odBoxOk 12
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_47 :
    b4_10bbab_odBoxOk 12
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_48 :
    b4_10bbab_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_49 :
    b4_10bbab_odBoxOk 12
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_50 :
    b4_10bbab_odBoxOk 12
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_51 :
    b4_10bbab_odBoxOk 12
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_52 :
    b4_10bbab_odBoxOk 12
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_53 :
    b4_10bbab_odBoxOk 12
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_54 :
    b4_10bbab_odBoxOk 12
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_55 :
    b4_10bbab_odBoxOk 12
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_56 :
    b4_10bbab_odBoxOk 12
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_57 :
    b4_10bbab_odBoxOk 12
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_58 :
    b4_10bbab_odBoxOk 12
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_59 :
    b4_10bbab_odBoxOk 12
      ⟨42, 44, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_60 :
    b4_10bbab_odBoxOk 12
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbab_od12_61 :
    b4_10bbab_odBoxOk 12
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_10bbab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbab_pPos b4_10bbab_pNeg b4_10bbab_pPosCol b4_10bbab_pNegCol
      10361 10368 27450 27475 20000 12
      48 1 13 1 b4_10bbab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbab_od12_61 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
