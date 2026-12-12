/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T08R00Core

/-!
# Mixed Odd Chunk 11 for `[0.516875,0.516938]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `m9t08r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08r_00_od12_0 :
    m9t08r_00_odBoxOk 12
      ⟨52, 53, 4, 47, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_1 :
    m9t08r_00_odBoxOk 12
      ⟨106, 107, 8, 47, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_2 :
    m9t08r_00_odBoxOk 12
      ⟨107, 108, 8, 47, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_3 :
    m9t08r_00_odBoxOk 12
      ⟨108, 109, 8, 47, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_4 :
    m9t08r_00_odBoxOk 12
      ⟨109, 110, 8, 47, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_5 :
    m9t08r_00_odBoxOk 12
      ⟨110, 111, 8, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_6 :
    m9t08r_00_odBoxOk 12
      ⟨111, 112, 8, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_7 :
    m9t08r_00_odBoxOk 12
      ⟨112, 113, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_8 :
    m9t08r_00_odBoxOk 12
      ⟨113, 114, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_9 :
    m9t08r_00_odBoxOk 12
      ⟨114, 115, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_10 :
    m9t08r_00_odBoxOk 12
      ⟨115, 116, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_11 :
    m9t08r_00_odBoxOk 12
      ⟨116, 117, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_12 :
    m9t08r_00_odBoxOk 12
      ⟨117, 118, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_13 :
    m9t08r_00_odBoxOk 12
      ⟨118, 119, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_14 :
    m9t08r_00_odBoxOk 12
      ⟨119, 120, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_15 :
    m9t08r_00_odBoxOk 12
      ⟨120, 121, 8, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_16 :
    m9t08r_00_odBoxOk 12
      ⟨121, 122, 8, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_17 :
    m9t08r_00_odBoxOk 12
      ⟨61, 62, 4, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_18 :
    m9t08r_00_odBoxOk 12
      ⟨62, 63, 4, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_19 :
    m9t08r_00_odBoxOk 12
      ⟨63, 64, 4, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_20 :
    m9t08r_00_odBoxOk 12
      ⟨64, 65, 4, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_21 :
    m9t08r_00_odBoxOk 12
      ⟨65, 66, 4, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_22 :
    m9t08r_00_odBoxOk 12
      ⟨66, 67, 4, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_23 :
    m9t08r_00_odBoxOk 12
      ⟨67, 68, 4, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_24 :
    m9t08r_00_odBoxOk 12
      ⟨68, 69, 4, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_25 :
    m9t08r_00_odBoxOk 12
      ⟨69, 70, 4, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_26 :
    m9t08r_00_odBoxOk 12
      ⟨70, 71, 4, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_27 :
    m9t08r_00_odBoxOk 12
      ⟨71, 72, 4, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_28 :
    m9t08r_00_odBoxOk 12
      ⟨72, 73, 4, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_29 :
    m9t08r_00_odBoxOk 12
      ⟨73, 74, 4, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_30 :
    m9t08r_00_odBoxOk 12
      ⟨74, 75, 4, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_31 :
    m9t08r_00_odBoxOk 12
      ⟨75, 77, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_32 :
    m9t08r_00_odBoxOk 12
      ⟨77, 79, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_33 :
    m9t08r_00_odBoxOk 12
      ⟨79, 81, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_34 :
    m9t08r_00_odBoxOk 12
      ⟨81, 83, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_35 :
    m9t08r_00_odBoxOk 12
      ⟨83, 85, 4, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_36 :
    m9t08r_00_odBoxOk 12
      ⟨85, 87, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_37 :
    m9t08r_00_odBoxOk 12
      ⟨87, 89, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_38 :
    m9t08r_00_odBoxOk 12
      ⟨89, 91, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_39 :
    m9t08r_00_odBoxOk 12
      ⟨91, 93, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_40 :
    m9t08r_00_odBoxOk 12
      ⟨93, 95, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_41 :
    m9t08r_00_odBoxOk 12
      ⟨95, 97, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_42 :
    m9t08r_00_odBoxOk 12
      ⟨97, 99, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_43 :
    m9t08r_00_odBoxOk 12
      ⟨99, 101, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_44 :
    m9t08r_00_odBoxOk 12
      ⟨101, 103, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_45 :
    m9t08r_00_odBoxOk 12
      ⟨103, 107, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_46 :
    m9t08r_00_odBoxOk 12
      ⟨107, 111, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_47 :
    m9t08r_00_odBoxOk 12
      ⟨111, 115, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_48 :
    m9t08r_00_odBoxOk 12
      ⟨115, 119, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_49 :
    m9t08r_00_odBoxOk 12
      ⟨119, 123, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_50 :
    m9t08r_00_odBoxOk 12
      ⟨123, 127, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_51 :
    m9t08r_00_odBoxOk 12
      ⟨127, 131, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_52 :
    m9t08r_00_odBoxOk 12
      ⟨131, 135, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_53 :
    m9t08r_00_odBoxOk 12
      ⟨135, 139, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_54 :
    m9t08r_00_odBoxOk 12
      ⟨139, 143, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_55 :
    m9t08r_00_odBoxOk 12
      ⟨143, 147, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_56 :
    m9t08r_00_odBoxOk 12
      ⟨147, 151, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_57 :
    m9t08r_00_odBoxOk 12
      ⟨151, 155, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_58 :
    m9t08r_00_odBoxOk 12
      ⟨155, 159, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_59 :
    m9t08r_00_odBoxOk 12
      ⟨159, 163, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_60 :
    m9t08r_00_odBoxOk 12
      ⟨163, 167, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_61 :
    m9t08r_00_odBoxOk 12
      ⟨167, 171, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_62 :
    m9t08r_00_odBoxOk 12
      ⟨171, 179, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_63 :
    m9t08r_00_odBoxOk 12
      ⟨179, 187, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_64 :
    m9t08r_00_odBoxOk 12
      ⟨187, 195, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_65 :
    m9t08r_00_odBoxOk 12
      ⟨195, 203, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_66 :
    m9t08r_00_odBoxOk 12
      ⟨203, 211, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_67 :
    m9t08r_00_odBoxOk 12
      ⟨211, 219, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_68 :
    m9t08r_00_odBoxOk 12
      ⟨219, 227, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_69 :
    m9t08r_00_odBoxOk 12
      ⟨454, 467, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od12_70 :
    m9t08r_00_odBoxOk 12
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 12
      60 1 13 1 m9t08r_00_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od12_70 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od13_0 :
    m9t08r_00_odBoxOk 13
      ⟨112, 113, 8, 46, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_1 :
    m9t08r_00_odBoxOk 13
      ⟨113, 114, 8, 46, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_2 :
    m9t08r_00_odBoxOk 13
      ⟨114, 115, 8, 46, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_3 :
    m9t08r_00_odBoxOk 13
      ⟨115, 116, 8, 46, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_4 :
    m9t08r_00_odBoxOk 13
      ⟨116, 117, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_5 :
    m9t08r_00_odBoxOk 13
      ⟨117, 118, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_6 :
    m9t08r_00_odBoxOk 13
      ⟨118, 119, 8, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_7 :
    m9t08r_00_odBoxOk 13
      ⟨119, 120, 8, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_8 :
    m9t08r_00_odBoxOk 13
      ⟨120, 121, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_9 :
    m9t08r_00_odBoxOk 13
      ⟨121, 123, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_10 :
    m9t08r_00_odBoxOk 13
      ⟨123, 125, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_11 :
    m9t08r_00_odBoxOk 13
      ⟨125, 127, 8, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_12 :
    m9t08r_00_odBoxOk 13
      ⟨127, 129, 8, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_13 :
    m9t08r_00_odBoxOk 13
      ⟨129, 131, 8, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_14 :
    m9t08r_00_odBoxOk 13
      ⟨131, 133, 8, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_15 :
    m9t08r_00_odBoxOk 13
      ⟨133, 137, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_16 :
    m9t08r_00_odBoxOk 13
      ⟨137, 141, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_17 :
    m9t08r_00_odBoxOk 13
      ⟨141, 145, 8, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_18 :
    m9t08r_00_odBoxOk 13
      ⟨145, 149, 8, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_19 :
    m9t08r_00_odBoxOk 13
      ⟨149, 153, 8, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_20 :
    m9t08r_00_odBoxOk 13
      ⟨153, 157, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_21 :
    m9t08r_00_odBoxOk 13
      ⟨157, 161, 8, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_22 :
    m9t08r_00_odBoxOk 13
      ⟨161, 165, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_23 :
    m9t08r_00_odBoxOk 13
      ⟨165, 169, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_24 :
    m9t08r_00_odBoxOk 13
      ⟨169, 173, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_25 :
    m9t08r_00_odBoxOk 13
      ⟨173, 177, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_26 :
    m9t08r_00_odBoxOk 13
      ⟨177, 181, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_27 :
    m9t08r_00_odBoxOk 13
      ⟨181, 189, 8, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_28 :
    m9t08r_00_odBoxOk 13
      ⟨189, 197, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_29 :
    m9t08r_00_odBoxOk 13
      ⟨197, 205, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_30 :
    m9t08r_00_odBoxOk 13
      ⟨205, 213, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_31 :
    m9t08r_00_odBoxOk 13
      ⟨213, 221, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_32 :
    m9t08r_00_odBoxOk 13
      ⟨221, 229, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_33 :
    m9t08r_00_odBoxOk 13
      ⟨229, 237, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_34 :
    m9t08r_00_odBoxOk 13
      ⟨237, 245, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_35 :
    m9t08r_00_odBoxOk 13
      ⟨245, 253, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_36 :
    m9t08r_00_odBoxOk 13
      ⟨253, 261, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_37 :
    m9t08r_00_odBoxOk 13
      ⟨261, 269, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_38 :
    m9t08r_00_odBoxOk 13
      ⟨269, 277, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_39 :
    m9t08r_00_odBoxOk 13
      ⟨277, 285, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_40 :
    m9t08r_00_odBoxOk 13
      ⟨285, 293, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_41 :
    m9t08r_00_odBoxOk 13
      ⟨293, 301, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_42 :
    m9t08r_00_odBoxOk 13
      ⟨301, 309, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_43 :
    m9t08r_00_odBoxOk 13
      ⟨309, 317, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_44 :
    m9t08r_00_odBoxOk 13
      ⟨317, 333, 8, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_45 :
    m9t08r_00_odBoxOk 13
      ⟨333, 349, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_46 :
    m9t08r_00_odBoxOk 13
      ⟨349, 365, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_47 :
    m9t08r_00_odBoxOk 13
      ⟨365, 381, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_48 :
    m9t08r_00_odBoxOk 13
      ⟨381, 397, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_49 :
    m9t08r_00_odBoxOk 13
      ⟨397, 413, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_50 :
    m9t08r_00_odBoxOk 13
      ⟨413, 429, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_51 :
    m9t08r_00_odBoxOk 13
      ⟨429, 445, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_52 :
    m9t08r_00_odBoxOk 13
      ⟨445, 461, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od13_53 :
    m9t08r_00_odBoxOk 13
      ⟨461, 480, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 13
      60 1 14 1 m9t08r_00_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od13_53 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od14_0 :
    m9t08r_00_odBoxOk 14
      ⟨60, 61, 4, 45, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_1 :
    m9t08r_00_odBoxOk 14
      ⟨61, 62, 4, 45, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_2 :
    m9t08r_00_odBoxOk 14
      ⟨62, 63, 4, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_3 :
    m9t08r_00_odBoxOk 14
      ⟨63, 64, 4, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_4 :
    m9t08r_00_odBoxOk 14
      ⟨64, 65, 4, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_5 :
    m9t08r_00_odBoxOk 14
      ⟨65, 66, 4, 44, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_6 :
    m9t08r_00_odBoxOk 14
      ⟨66, 67, 4, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_7 :
    m9t08r_00_odBoxOk 14
      ⟨67, 68, 4, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_8 :
    m9t08r_00_odBoxOk 14
      ⟨68, 69, 4, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_9 :
    m9t08r_00_odBoxOk 14
      ⟨69, 70, 4, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_10 :
    m9t08r_00_odBoxOk 14
      ⟨70, 71, 4, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_11 :
    m9t08r_00_odBoxOk 14
      ⟨71, 72, 4, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_12 :
    m9t08r_00_odBoxOk 14
      ⟨72, 73, 4, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_13 :
    m9t08r_00_odBoxOk 14
      ⟨73, 74, 4, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_14 :
    m9t08r_00_odBoxOk 14
      ⟨74, 75, 4, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_15 :
    m9t08r_00_odBoxOk 14
      ⟨75, 76, 4, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_16 :
    m9t08r_00_odBoxOk 14
      ⟨76, 77, 4, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_17 :
    m9t08r_00_odBoxOk 14
      ⟨77, 78, 4, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_18 :
    m9t08r_00_odBoxOk 14
      ⟨78, 79, 4, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_19 :
    m9t08r_00_odBoxOk 14
      ⟨79, 81, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_20 :
    m9t08r_00_odBoxOk 14
      ⟨81, 83, 4, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_21 :
    m9t08r_00_odBoxOk 14
      ⟨83, 85, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_22 :
    m9t08r_00_odBoxOk 14
      ⟨85, 87, 4, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_23 :
    m9t08r_00_odBoxOk 14
      ⟨87, 89, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_24 :
    m9t08r_00_odBoxOk 14
      ⟨89, 91, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_25 :
    m9t08r_00_odBoxOk 14
      ⟨91, 93, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_26 :
    m9t08r_00_odBoxOk 14
      ⟨93, 95, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_27 :
    m9t08r_00_odBoxOk 14
      ⟨95, 97, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_28 :
    m9t08r_00_odBoxOk 14
      ⟨97, 99, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_29 :
    m9t08r_00_odBoxOk 14
      ⟨99, 101, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_30 :
    m9t08r_00_odBoxOk 14
      ⟨101, 103, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_31 :
    m9t08r_00_odBoxOk 14
      ⟨103, 105, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_32 :
    m9t08r_00_odBoxOk 14
      ⟨105, 109, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_33 :
    m9t08r_00_odBoxOk 14
      ⟨109, 113, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_34 :
    m9t08r_00_odBoxOk 14
      ⟨113, 117, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_35 :
    m9t08r_00_odBoxOk 14
      ⟨117, 121, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_36 :
    m9t08r_00_odBoxOk 14
      ⟨121, 125, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_37 :
    m9t08r_00_odBoxOk 14
      ⟨125, 129, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_38 :
    m9t08r_00_odBoxOk 14
      ⟨129, 133, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_39 :
    m9t08r_00_odBoxOk 14
      ⟨133, 137, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_40 :
    m9t08r_00_odBoxOk 14
      ⟨137, 141, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_41 :
    m9t08r_00_odBoxOk 14
      ⟨141, 145, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_42 :
    m9t08r_00_odBoxOk 14
      ⟨145, 149, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_43 :
    m9t08r_00_odBoxOk 14
      ⟨149, 153, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_44 :
    m9t08r_00_odBoxOk 14
      ⟨153, 157, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_45 :
    m9t08r_00_odBoxOk 14
      ⟨157, 161, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_46 :
    m9t08r_00_odBoxOk 14
      ⟨161, 165, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_47 :
    m9t08r_00_odBoxOk 14
      ⟨165, 169, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_48 :
    m9t08r_00_odBoxOk 14
      ⟨169, 177, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_49 :
    m9t08r_00_odBoxOk 14
      ⟨177, 185, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_50 :
    m9t08r_00_odBoxOk 14
      ⟨185, 193, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_51 :
    m9t08r_00_odBoxOk 14
      ⟨193, 201, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_52 :
    m9t08r_00_odBoxOk 14
      ⟨201, 209, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_53 :
    m9t08r_00_odBoxOk 14
      ⟨209, 217, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_54 :
    m9t08r_00_odBoxOk 14
      ⟨217, 225, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_55 :
    m9t08r_00_odBoxOk 14
      ⟨450, 465, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od14_56 :
    m9t08r_00_odBoxOk 14
      ⟨465, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 14
      60 1 15 1 m9t08r_00_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od14_56 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08r_00_od15_0 :
    m9t08r_00_odBoxOk 15
      ⟨64, 65, 4, 44, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_1 :
    m9t08r_00_odBoxOk 15
      ⟨130, 131, 8, 44, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_2 :
    m9t08r_00_odBoxOk 15
      ⟨131, 132, 8, 44, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_3 :
    m9t08r_00_odBoxOk 15
      ⟨132, 133, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_4 :
    m9t08r_00_odBoxOk 15
      ⟨133, 134, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_5 :
    m9t08r_00_odBoxOk 15
      ⟨134, 135, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_6 :
    m9t08r_00_odBoxOk 15
      ⟨135, 137, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_7 :
    m9t08r_00_odBoxOk 15
      ⟨137, 139, 8, 43, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_8 :
    m9t08r_00_odBoxOk 15
      ⟨139, 141, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_9 :
    m9t08r_00_odBoxOk 15
      ⟨141, 143, 8, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_10 :
    m9t08r_00_odBoxOk 15
      ⟨143, 145, 8, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_11 :
    m9t08r_00_odBoxOk 15
      ⟨145, 149, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_12 :
    m9t08r_00_odBoxOk 15
      ⟨149, 153, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_13 :
    m9t08r_00_odBoxOk 15
      ⟨153, 157, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_14 :
    m9t08r_00_odBoxOk 15
      ⟨157, 161, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_15 :
    m9t08r_00_odBoxOk 15
      ⟨161, 165, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_16 :
    m9t08r_00_odBoxOk 15
      ⟨165, 169, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_17 :
    m9t08r_00_odBoxOk 15
      ⟨169, 173, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_18 :
    m9t08r_00_odBoxOk 15
      ⟨173, 177, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_19 :
    m9t08r_00_odBoxOk 15
      ⟨177, 181, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_20 :
    m9t08r_00_odBoxOk 15
      ⟨181, 185, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_21 :
    m9t08r_00_odBoxOk 15
      ⟨185, 193, 8, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_22 :
    m9t08r_00_odBoxOk 15
      ⟨193, 201, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_23 :
    m9t08r_00_odBoxOk 15
      ⟨201, 209, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_24 :
    m9t08r_00_odBoxOk 15
      ⟨209, 217, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_25 :
    m9t08r_00_odBoxOk 15
      ⟨217, 225, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_26 :
    m9t08r_00_odBoxOk 15
      ⟨225, 233, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_27 :
    m9t08r_00_odBoxOk 15
      ⟨233, 241, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_28 :
    m9t08r_00_odBoxOk 15
      ⟨241, 249, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_29 :
    m9t08r_00_odBoxOk 15
      ⟨249, 257, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_30 :
    m9t08r_00_odBoxOk 15
      ⟨257, 265, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_31 :
    m9t08r_00_odBoxOk 15
      ⟨265, 273, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_32 :
    m9t08r_00_odBoxOk 15
      ⟨273, 281, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_33 :
    m9t08r_00_odBoxOk 15
      ⟨281, 289, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_34 :
    m9t08r_00_odBoxOk 15
      ⟨289, 297, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_35 :
    m9t08r_00_odBoxOk 15
      ⟨297, 305, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_36 :
    m9t08r_00_odBoxOk 15
      ⟨305, 313, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_37 :
    m9t08r_00_odBoxOk 15
      ⟨313, 321, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_38 :
    m9t08r_00_odBoxOk 15
      ⟨321, 329, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_39 :
    m9t08r_00_odBoxOk 15
      ⟨329, 345, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_40 :
    m9t08r_00_odBoxOk 15
      ⟨345, 361, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_41 :
    m9t08r_00_odBoxOk 15
      ⟨361, 377, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_42 :
    m9t08r_00_odBoxOk 15
      ⟨377, 393, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_43 :
    m9t08r_00_odBoxOk 15
      ⟨393, 409, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_44 :
    m9t08r_00_odBoxOk 15
      ⟨409, 425, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_45 :
    m9t08r_00_odBoxOk 15
      ⟨425, 441, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_46 :
    m9t08r_00_odBoxOk 15
      ⟨441, 457, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08r_00_od15_47 :
    m9t08r_00_odBoxOk 15
      ⟨457, 480, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08r_00_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08r_00_pPos m9t08r_00_pNeg m9t08r_00_pPosCol m9t08r_00_pNegCol
      8270 8271 22374 22376 16000 15
      60 1 16 1 m9t08r_00_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08r_00_od15_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
