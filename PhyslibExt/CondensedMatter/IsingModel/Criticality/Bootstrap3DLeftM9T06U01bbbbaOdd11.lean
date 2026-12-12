/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbbaCore

/-!
# Mixed Odd Chunk 11 for `[0.516875,0.517]x[1.39625,1.396375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m9t06u_01bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbbba_od11_0 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨96, 97, 8, 36, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_1 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨97, 98, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_2 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨98, 99, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_3 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨99, 100, 8, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_4 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_5 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_6 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_7 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨203, 205, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_8 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨205, 207, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_9 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_10 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_11 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_12 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨213, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_13 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨215, 219, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_14 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨219, 223, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_15 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨223, 227, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_16 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨227, 231, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_17 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨231, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_18 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨235, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_19 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨239, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_20 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨243, 251, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_21 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨251, 259, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_22 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_23 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨267, 275, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_24 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨275, 283, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_25 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_26 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_27 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_28 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_29 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_30 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨323, 331, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_31 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨331, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_32 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨339, 347, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_33 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨347, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_34 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨355, 371, 16, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_35 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨371, 387, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_36 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨387, 403, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_37 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨403, 419, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_38 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨419, 435, 16, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_39 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨435, 451, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_40 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨451, 467, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_41 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨467, 483, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_42 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨483, 499, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_43 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨499, 515, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_44 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨515, 531, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_45 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨531, 547, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_46 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨547, 563, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_47 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨563, 579, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_48 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨579, 595, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_49 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨595, 611, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_50 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨611, 643, 16, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_51 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨643, 675, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_52 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨675, 707, 16, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_53 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨1414, 1475, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od11_54 :
    m9t06u_01bbbba_odBoxOk 11
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_01bbbba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 11
      48 1 12 1 m9t06u_01bbbba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od11_54 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t06u_01bbbba_od12_0 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_1 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨53, 54, 4, 35, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_2 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_3 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_4 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_5 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨111, 112, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_6 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨112, 113, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_7 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_8 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_9 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_10 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_11 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_12 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨118, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_13 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨119, 120, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_14 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨120, 121, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_15 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨121, 122, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_16 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨122, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_17 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨123, 124, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_18 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_19 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨125, 126, 8, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_20 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨63, 64, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_21 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_22 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_23 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_24 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_25 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_26 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_27 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_28 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_29 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_30 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_31 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_32 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_33 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_34 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_35 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_36 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_37 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_38 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_39 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_40 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_41 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_42 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_43 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_44 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_45 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_46 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_47 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_48 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_49 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_50 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_51 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_52 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_53 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_54 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_55 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_56 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_57 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_58 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_59 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_60 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_61 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_62 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_63 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od12_64 :
    m9t06u_01bbbba_odBoxOk 12
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t06u_01bbbba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 12
      48 1 13 1 m9t06u_01bbbba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od12_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
