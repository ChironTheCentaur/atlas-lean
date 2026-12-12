/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaCore

/-!
# Mixed Odd Chunk 10 for `[0.516875,0.517]x[1.39725,1.397375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..12]` for `m9t07p_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbba_od10_0 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_1 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨90, 91, 8, 37, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_2 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_3 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_4 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_5 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_6 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_7 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_8 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_9 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_10 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_11 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_12 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_13 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_14 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_15 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_16 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_17 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_18 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_19 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_20 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_21 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_22 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨111, 112, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_23 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨112, 113, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_24 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨113, 114, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_25 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨114, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_26 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨115, 117, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_27 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_28 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_29 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨121, 123, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_30 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨123, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_31 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_32 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_33 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_34 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_35 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_36 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_37 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_38 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_39 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨141, 145, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_40 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨145, 149, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_41 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_42 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_43 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_44 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_45 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_46 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_47 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_48 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_49 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_50 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_51 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨189, 197, 8, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_52 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨197, 205, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_53 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_54 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_55 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_56 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_57 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_58 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_59 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_60 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_61 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_62 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_63 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨285, 293, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_64 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨293, 309, 8, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_65 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨309, 325, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_66 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_67 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_68 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od10_69 :
    m9t07p_03bbbba_odBoxOk 10
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_03bbbba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 10
      48 1 11 1 m9t07p_03bbbba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od10_69 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od11_0 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨96, 97, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_1 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_2 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_3 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨99, 100, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_4 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨100, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_5 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨101, 102, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_6 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨102, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_7 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_8 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_9 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_10 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_11 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨54, 55, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_12 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨55, 56, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_13 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_14 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_15 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_16 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨59, 61, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_17 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_18 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_19 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_20 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_21 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_22 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_23 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_24 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_25 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_26 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_27 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨81, 85, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_28 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_29 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_30 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_31 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_32 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_33 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_34 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_35 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_36 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_37 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_38 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_39 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_40 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_41 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_42 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_43 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_44 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_45 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_46 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_47 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_48 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od11_49 :
    m9t07p_03bbbba_odBoxOk 11
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_03bbbba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 11
      48 1 12 1 m9t07p_03bbbba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od11_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od12_0 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_1 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_2 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_3 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_4 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_5 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨111, 112, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_6 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨112, 113, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_7 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_8 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_9 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_10 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_11 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨117, 118, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_12 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨118, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_13 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨119, 121, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_14 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨121, 123, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_15 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_16 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_17 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_18 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_19 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨131, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_20 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_21 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨135, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_22 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_23 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_24 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_25 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_26 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_27 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨147, 151, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_28 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨151, 155, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_29 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_30 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨159, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_31 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_32 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_33 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_34 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_35 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_36 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_37 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_38 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_39 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨195, 203, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_40 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨203, 211, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_41 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_42 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_43 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_44 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_45 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_46 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_47 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_48 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨267, 275, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_49 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨275, 283, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_50 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨283, 291, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_51 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_52 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨299, 315, 8, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_53 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨315, 331, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_54 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_55 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_56 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od12_57 :
    m9t07p_03bbbba_odBoxOk 12
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_03bbbba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 12
      48 1 13 1 m9t07p_03bbbba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od12_57 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
