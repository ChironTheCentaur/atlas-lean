/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17bababCore

/-!
# Mixed Odd Chunk 8 for `[0.512,0.512375]x[1.289375,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7a_17babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17babab_od8_0 :
    m7a_17babab_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_1 :
    m7a_17babab_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_2 :
    m7a_17babab_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_3 :
    m7a_17babab_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_4 :
    m7a_17babab_odBoxOk 8
      ⟨150, 151, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_5 :
    m7a_17babab_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_6 :
    m7a_17babab_odBoxOk 8
      ⟨152, 153, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_7 :
    m7a_17babab_odBoxOk 8
      ⟨306, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_8 :
    m7a_17babab_odBoxOk 8
      ⟨307, 308, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_9 :
    m7a_17babab_odBoxOk 8
      ⟨308, 309, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_10 :
    m7a_17babab_odBoxOk 8
      ⟨309, 310, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_11 :
    m7a_17babab_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_12 :
    m7a_17babab_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_13 :
    m7a_17babab_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_14 :
    m7a_17babab_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_15 :
    m7a_17babab_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_16 :
    m7a_17babab_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_17 :
    m7a_17babab_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_18 :
    m7a_17babab_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_19 :
    m7a_17babab_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_20 :
    m7a_17babab_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_21 :
    m7a_17babab_odBoxOk 8
      ⟨160, 161, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_22 :
    m7a_17babab_odBoxOk 8
      ⟨161, 162, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_23 :
    m7a_17babab_odBoxOk 8
      ⟨162, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_24 :
    m7a_17babab_odBoxOk 8
      ⟨163, 164, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_25 :
    m7a_17babab_odBoxOk 8
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_26 :
    m7a_17babab_odBoxOk 8
      ⟨165, 166, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_27 :
    m7a_17babab_odBoxOk 8
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_28 :
    m7a_17babab_odBoxOk 8
      ⟨167, 168, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_29 :
    m7a_17babab_odBoxOk 8
      ⟨168, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_30 :
    m7a_17babab_odBoxOk 8
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_31 :
    m7a_17babab_odBoxOk 8
      ⟨85, 86, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_32 :
    m7a_17babab_odBoxOk 8
      ⟨86, 87, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_33 :
    m7a_17babab_odBoxOk 8
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_34 :
    m7a_17babab_odBoxOk 8
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_35 :
    m7a_17babab_odBoxOk 8
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_36 :
    m7a_17babab_odBoxOk 8
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_37 :
    m7a_17babab_odBoxOk 8
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_38 :
    m7a_17babab_odBoxOk 8
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_39 :
    m7a_17babab_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_40 :
    m7a_17babab_odBoxOk 8
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_41 :
    m7a_17babab_odBoxOk 8
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_42 :
    m7a_17babab_odBoxOk 8
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_43 :
    m7a_17babab_odBoxOk 8
      ⟨97, 99, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_44 :
    m7a_17babab_odBoxOk 8
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_45 :
    m7a_17babab_odBoxOk 8
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_46 :
    m7a_17babab_odBoxOk 8
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_47 :
    m7a_17babab_odBoxOk 8
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_48 :
    m7a_17babab_odBoxOk 8
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_49 :
    m7a_17babab_odBoxOk 8
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_50 :
    m7a_17babab_odBoxOk 8
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_51 :
    m7a_17babab_odBoxOk 8
      ⟨113, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_52 :
    m7a_17babab_odBoxOk 8
      ⟨115, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_53 :
    m7a_17babab_odBoxOk 8
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_54 :
    m7a_17babab_odBoxOk 8
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_55 :
    m7a_17babab_odBoxOk 8
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_56 :
    m7a_17babab_odBoxOk 8
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_57 :
    m7a_17babab_odBoxOk 8
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_58 :
    m7a_17babab_odBoxOk 8
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_59 :
    m7a_17babab_odBoxOk 8
      ⟨143, 151, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_60 :
    m7a_17babab_odBoxOk 8
      ⟨151, 159, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_61 :
    m7a_17babab_odBoxOk 8
      ⟨159, 167, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_62 :
    m7a_17babab_odBoxOk 8
      ⟨167, 175, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_63 :
    m7a_17babab_odBoxOk 8
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_64 :
    m7a_17babab_odBoxOk 8
      ⟨183, 191, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_65 :
    m7a_17babab_odBoxOk 8
      ⟨191, 199, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_66 :
    m7a_17babab_odBoxOk 8
      ⟨199, 207, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_67 :
    m7a_17babab_odBoxOk 8
      ⟨207, 223, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_68 :
    m7a_17babab_odBoxOk 8
      ⟨223, 239, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_69 :
    m7a_17babab_odBoxOk 8
      ⟨239, 255, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_70 :
    m7a_17babab_odBoxOk 8
      ⟨255, 271, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_71 :
    m7a_17babab_odBoxOk 8
      ⟨271, 287, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_72 :
    m7a_17babab_odBoxOk 8
      ⟨287, 303, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_73 :
    m7a_17babab_odBoxOk 8
      ⟨303, 319, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_74 :
    m7a_17babab_odBoxOk 8
      ⟨319, 351, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_75 :
    m7a_17babab_odBoxOk 8
      ⟨351, 383, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17babab_od8_76 :
    m7a_17babab_odBoxOk 8
      ⟨383, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m7a_17babab_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17babab_pPos m7a_17babab_pNeg m7a_17babab_pPosCol m7a_17babab_pNegCol
      4096 4099 10315 10320 8000 8
      48 1 9 1 m7a_17babab_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17babab_od8_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
