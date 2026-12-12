/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.406125,1.40625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t12_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04bbabb_od8_0 :
    m9t12_04bbabb_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_1 :
    m9t12_04bbabb_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_2 :
    m9t12_04bbabb_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_3 :
    m9t12_04bbabb_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_4 :
    m9t12_04bbabb_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_5 :
    m9t12_04bbabb_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_6 :
    m9t12_04bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_7 :
    m9t12_04bbabb_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_8 :
    m9t12_04bbabb_odBoxOk 8
      ⟨154, 155, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_9 :
    m9t12_04bbabb_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_10 :
    m9t12_04bbabb_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_11 :
    m9t12_04bbabb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_12 :
    m9t12_04bbabb_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_13 :
    m9t12_04bbabb_odBoxOk 8
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_14 :
    m9t12_04bbabb_odBoxOk 8
      ⟨315, 316, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_15 :
    m9t12_04bbabb_odBoxOk 8
      ⟨316, 317, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_16 :
    m9t12_04bbabb_odBoxOk 8
      ⟨317, 318, 32, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_17 :
    m9t12_04bbabb_odBoxOk 8
      ⟨318, 319, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_18 :
    m9t12_04bbabb_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_19 :
    m9t12_04bbabb_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_20 :
    m9t12_04bbabb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_21 :
    m9t12_04bbabb_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_22 :
    m9t12_04bbabb_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_23 :
    m9t12_04bbabb_odBoxOk 8
      ⟨162, 163, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_24 :
    m9t12_04bbabb_odBoxOk 8
      ⟨163, 164, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_25 :
    m9t12_04bbabb_odBoxOk 8
      ⟨164, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_26 :
    m9t12_04bbabb_odBoxOk 8
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_27 :
    m9t12_04bbabb_odBoxOk 8
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_28 :
    m9t12_04bbabb_odBoxOk 8
      ⟨167, 168, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_29 :
    m9t12_04bbabb_odBoxOk 8
      ⟨84, 85, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_30 :
    m9t12_04bbabb_odBoxOk 8
      ⟨85, 86, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_31 :
    m9t12_04bbabb_odBoxOk 8
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_32 :
    m9t12_04bbabb_odBoxOk 8
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_33 :
    m9t12_04bbabb_odBoxOk 8
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_34 :
    m9t12_04bbabb_odBoxOk 8
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_35 :
    m9t12_04bbabb_odBoxOk 8
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_36 :
    m9t12_04bbabb_odBoxOk 8
      ⟨91, 93, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_37 :
    m9t12_04bbabb_odBoxOk 8
      ⟨93, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_38 :
    m9t12_04bbabb_odBoxOk 8
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_39 :
    m9t12_04bbabb_odBoxOk 8
      ⟨97, 99, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_40 :
    m9t12_04bbabb_odBoxOk 8
      ⟨99, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_41 :
    m9t12_04bbabb_odBoxOk 8
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_42 :
    m9t12_04bbabb_odBoxOk 8
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_43 :
    m9t12_04bbabb_odBoxOk 8
      ⟨105, 107, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_44 :
    m9t12_04bbabb_odBoxOk 8
      ⟨107, 109, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_45 :
    m9t12_04bbabb_odBoxOk 8
      ⟨109, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_46 :
    m9t12_04bbabb_odBoxOk 8
      ⟨113, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_47 :
    m9t12_04bbabb_odBoxOk 8
      ⟨117, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_48 :
    m9t12_04bbabb_odBoxOk 8
      ⟨121, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_49 :
    m9t12_04bbabb_odBoxOk 8
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_50 :
    m9t12_04bbabb_odBoxOk 8
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_51 :
    m9t12_04bbabb_odBoxOk 8
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_52 :
    m9t12_04bbabb_odBoxOk 8
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_53 :
    m9t12_04bbabb_odBoxOk 8
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_54 :
    m9t12_04bbabb_odBoxOk 8
      ⟨145, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_55 :
    m9t12_04bbabb_odBoxOk 8
      ⟨153, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_56 :
    m9t12_04bbabb_odBoxOk 8
      ⟨161, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_57 :
    m9t12_04bbabb_odBoxOk 8
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_58 :
    m9t12_04bbabb_odBoxOk 8
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_59 :
    m9t12_04bbabb_odBoxOk 8
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_60 :
    m9t12_04bbabb_odBoxOk 8
      ⟨193, 201, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_61 :
    m9t12_04bbabb_odBoxOk 8
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_62 :
    m9t12_04bbabb_odBoxOk 8
      ⟨209, 225, 8, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_63 :
    m9t12_04bbabb_odBoxOk 8
      ⟨225, 241, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_64 :
    m9t12_04bbabb_odBoxOk 8
      ⟨241, 257, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_65 :
    m9t12_04bbabb_odBoxOk 8
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_66 :
    m9t12_04bbabb_odBoxOk 8
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_67 :
    m9t12_04bbabb_odBoxOk 8
      ⟨289, 305, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_68 :
    m9t12_04bbabb_odBoxOk 8
      ⟨305, 321, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_69 :
    m9t12_04bbabb_odBoxOk 8
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_70 :
    m9t12_04bbabb_odBoxOk 8
      ⟨337, 369, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbabb_od8_71 :
    m9t12_04bbabb_odBoxOk 8
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_04bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbabb_pPos m9t12_04bbabb_pNeg m9t12_04bbabb_pPosCol m9t12_04bbabb_pNegCol
      4135 4136 11249 11250 8000 8
      48 1 9 1 m9t12_04bbabb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbabb_od8_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
