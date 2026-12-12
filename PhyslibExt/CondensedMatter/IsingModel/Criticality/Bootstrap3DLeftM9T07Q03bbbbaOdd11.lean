/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbbaCore

/-!
# Mixed Odd Chunk 11 for `[0.516875,0.517]x[1.39825,1.398375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..16]` for `m9t07q_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbbba_od12_0 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_1 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨53, 54, 4, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_2 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨108, 109, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_3 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨109, 110, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_4 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨110, 111, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_5 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨111, 112, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_6 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨112, 113, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_7 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_8 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_9 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_10 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_11 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨117, 119, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_12 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨119, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_13 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_14 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨123, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_15 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨125, 127, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_16 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_17 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_18 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_19 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_20 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨135, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_21 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_22 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_23 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_24 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_25 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨145, 149, 8, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_26 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_27 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_28 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_29 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_30 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_31 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_32 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_33 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_34 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_35 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_36 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_37 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_38 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨197, 205, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_39 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨205, 213, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_40 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_41 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_42 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_43 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_44 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_45 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_46 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_47 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_48 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_49 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨285, 293, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_50 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨293, 301, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_51 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨301, 309, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_52 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨309, 325, 8, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_53 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨325, 341, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_54 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨341, 357, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_55 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od12_56 :
    m9t07q_03bbbba_odBoxOk 12
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bbbba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 12
      48 1 13 1 m9t07q_03bbbba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od12_56 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07q_03bbbba_od13_0 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨112, 113, 8, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_1 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨113, 114, 8, 34, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_2 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨114, 115, 8, 34, 11, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_3 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨115, 116, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_4 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_5 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_6 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨118, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_7 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨119, 121, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_8 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_9 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨123, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_10 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_11 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_12 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_13 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨131, 135, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_14 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨135, 139, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_15 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_16 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_17 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨147, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_18 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_19 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_20 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_21 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_22 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_23 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨171, 179, 8, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_24 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_25 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨187, 195, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_26 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨195, 203, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_27 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨203, 211, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_28 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨211, 219, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_29 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_30 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_31 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_32 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_33 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_34 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_35 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_36 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_37 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_38 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨291, 299, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_39 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨299, 307, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_40 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_41 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨315, 331, 8, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_42 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨331, 347, 8, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_43 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨347, 363, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_44 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨726, 747, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od13_45 :
    m9t07q_03bbbba_odBoxOk 13
      ⟨747, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bbbba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 13
      48 1 14 1 m9t07q_03bbbba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od13_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07q_03bbbba_od14_0 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_1 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨61, 62, 4, 33, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_2 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨62, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_3 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨63, 64, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_4 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨64, 65, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_5 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨65, 66, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_6 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_7 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_8 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_9 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_10 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_11 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_12 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_13 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_14 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_15 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_16 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_17 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_18 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_19 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_20 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_21 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_22 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_23 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_24 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_25 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_26 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_27 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_28 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_29 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_30 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_31 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_32 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_33 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_34 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_35 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_36 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_37 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_38 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_39 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_40 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨37, 38, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_41 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_42 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_43 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_44 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_45 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od14_46 :
    m9t07q_03bbbba_odBoxOk 14
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bbbba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 14
      48 1 15 1 m9t07q_03bbbba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od14_46 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07q_03bbbba_od15_0 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨64, 65, 4, 32, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_1 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨65, 66, 4, 32, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_2 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨66, 67, 4, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_3 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_4 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨68, 69, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_5 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_6 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_7 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_8 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨36, 37, 2, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_9 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_10 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_11 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_12 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_13 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_14 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_15 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_16 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨22, 23, 1, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_17 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_18 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_19 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_20 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_21 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_22 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_23 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_24 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_25 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_26 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_27 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_28 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_29 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_30 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_31 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_32 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_33 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_34 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_35 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_36 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od15_37 :
    m9t07q_03bbbba_odBoxOk 15
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bbbba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 15
      48 1 16 1 m9t07q_03bbbba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od15_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07q_03bbbba_od16_0 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_1 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_2 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨70, 71, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_3 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_4 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_5 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_6 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_7 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_8 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_9 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_10 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_11 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_12 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨80, 81, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_13 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_14 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_15 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_16 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_17 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_18 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_19 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_20 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_21 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_22 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_23 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_24 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_25 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_26 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_27 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_28 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_29 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_30 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_31 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_32 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_33 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_34 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_35 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_36 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_37 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_38 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_39 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_40 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od16_41 :
    m9t07q_03bbbba_odBoxOk 16
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07q_03bbbba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 16
      48 1 17 1 m9t07q_03bbbba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od16_41 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
