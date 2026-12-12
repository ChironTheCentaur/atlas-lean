/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807bbaCore

/-!
# Mixed Odd Chunk 11 for `[0.51675,0.517]x[1.3995,1.39975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m9t08_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07bba_od11_0 :
    m9t08_07bba_odBoxOk 11
      ⟨96, 97, 8, 48, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_1 :
    m9t08_07bba_odBoxOk 11
      ⟨97, 98, 8, 48, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_2 :
    m9t08_07bba_odBoxOk 11
      ⟨98, 99, 8, 48, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_3 :
    m9t08_07bba_odBoxOk 11
      ⟨99, 100, 8, 48, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_4 :
    m9t08_07bba_odBoxOk 11
      ⟨200, 201, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_5 :
    m9t08_07bba_odBoxOk 11
      ⟨201, 202, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_6 :
    m9t08_07bba_odBoxOk 11
      ⟨202, 203, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_7 :
    m9t08_07bba_odBoxOk 11
      ⟨203, 204, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_8 :
    m9t08_07bba_odBoxOk 11
      ⟨204, 205, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_9 :
    m9t08_07bba_odBoxOk 11
      ⟨205, 207, 16, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_10 :
    m9t08_07bba_odBoxOk 11
      ⟨207, 209, 16, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_11 :
    m9t08_07bba_odBoxOk 11
      ⟨209, 211, 16, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_12 :
    m9t08_07bba_odBoxOk 11
      ⟨211, 213, 16, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_13 :
    m9t08_07bba_odBoxOk 11
      ⟨213, 215, 16, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_14 :
    m9t08_07bba_odBoxOk 11
      ⟨215, 219, 16, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_15 :
    m9t08_07bba_odBoxOk 11
      ⟨219, 223, 16, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_16 :
    m9t08_07bba_odBoxOk 11
      ⟨223, 227, 16, 47, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_17 :
    m9t08_07bba_odBoxOk 11
      ⟨227, 231, 16, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_18 :
    m9t08_07bba_odBoxOk 11
      ⟨231, 235, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_19 :
    m9t08_07bba_odBoxOk 11
      ⟨235, 239, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_20 :
    m9t08_07bba_odBoxOk 11
      ⟨239, 243, 16, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_21 :
    m9t08_07bba_odBoxOk 11
      ⟨243, 251, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_22 :
    m9t08_07bba_odBoxOk 11
      ⟨251, 259, 16, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_23 :
    m9t08_07bba_odBoxOk 11
      ⟨259, 267, 16, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_24 :
    m9t08_07bba_odBoxOk 11
      ⟨267, 275, 16, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_25 :
    m9t08_07bba_odBoxOk 11
      ⟨275, 283, 16, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_26 :
    m9t08_07bba_odBoxOk 11
      ⟨283, 291, 16, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_27 :
    m9t08_07bba_odBoxOk 11
      ⟨291, 299, 16, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_28 :
    m9t08_07bba_odBoxOk 11
      ⟨299, 307, 16, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_29 :
    m9t08_07bba_odBoxOk 11
      ⟨307, 315, 16, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_30 :
    m9t08_07bba_odBoxOk 11
      ⟨315, 323, 16, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_31 :
    m9t08_07bba_odBoxOk 11
      ⟨323, 331, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_32 :
    m9t08_07bba_odBoxOk 11
      ⟨331, 339, 16, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_33 :
    m9t08_07bba_odBoxOk 11
      ⟨339, 347, 16, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_34 :
    m9t08_07bba_odBoxOk 11
      ⟨347, 355, 16, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_35 :
    m9t08_07bba_odBoxOk 11
      ⟨355, 363, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_36 :
    m9t08_07bba_odBoxOk 11
      ⟨363, 371, 16, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_37 :
    m9t08_07bba_odBoxOk 11
      ⟨371, 387, 16, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_38 :
    m9t08_07bba_odBoxOk 11
      ⟨387, 403, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_39 :
    m9t08_07bba_odBoxOk 11
      ⟨403, 419, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_40 :
    m9t08_07bba_odBoxOk 11
      ⟨419, 435, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_41 :
    m9t08_07bba_odBoxOk 11
      ⟨435, 451, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_42 :
    m9t08_07bba_odBoxOk 11
      ⟨451, 467, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_43 :
    m9t08_07bba_odBoxOk 11
      ⟨467, 483, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_44 :
    m9t08_07bba_odBoxOk 11
      ⟨483, 499, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_45 :
    m9t08_07bba_odBoxOk 11
      ⟨499, 515, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_46 :
    m9t08_07bba_odBoxOk 11
      ⟨515, 531, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_47 :
    m9t08_07bba_odBoxOk 11
      ⟨531, 547, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_48 :
    m9t08_07bba_odBoxOk 11
      ⟨547, 563, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_49 :
    m9t08_07bba_odBoxOk 11
      ⟨563, 579, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_50 :
    m9t08_07bba_odBoxOk 11
      ⟨579, 595, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_51 :
    m9t08_07bba_odBoxOk 11
      ⟨595, 611, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_52 :
    m9t08_07bba_odBoxOk 11
      ⟨611, 627, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_53 :
    m9t08_07bba_odBoxOk 11
      ⟨627, 659, 16, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_54 :
    m9t08_07bba_odBoxOk 11
      ⟨659, 691, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_55 :
    m9t08_07bba_odBoxOk 11
      ⟨691, 723, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_56 :
    m9t08_07bba_odBoxOk 11
      ⟨723, 755, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_57 :
    m9t08_07bba_odBoxOk 11
      ⟨755, 787, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_58 :
    m9t08_07bba_odBoxOk 11
      ⟨787, 819, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_59 :
    m9t08_07bba_odBoxOk 11
      ⟨819, 851, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_60 :
    m9t08_07bba_odBoxOk 11
      ⟨851, 883, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_61 :
    m9t08_07bba_odBoxOk 11
      ⟨883, 915, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od11_62 :
    m9t08_07bba_odBoxOk 11
      ⟨915, 960, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_07bba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 11
      60 1 12 1 m9t08_07bba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od11_62 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_07bba_od12_0 :
    m9t08_07bba_odBoxOk 12
      ⟨52, 53, 4, 47, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_1 :
    m9t08_07bba_odBoxOk 12
      ⟨106, 107, 8, 47, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_2 :
    m9t08_07bba_odBoxOk 12
      ⟨107, 108, 8, 47, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_3 :
    m9t08_07bba_odBoxOk 12
      ⟨108, 109, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_4 :
    m9t08_07bba_odBoxOk 12
      ⟨109, 110, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_5 :
    m9t08_07bba_odBoxOk 12
      ⟨110, 111, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_6 :
    m9t08_07bba_odBoxOk 12
      ⟨111, 112, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_7 :
    m9t08_07bba_odBoxOk 12
      ⟨112, 113, 8, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_8 :
    m9t08_07bba_odBoxOk 12
      ⟨113, 114, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_9 :
    m9t08_07bba_odBoxOk 12
      ⟨114, 115, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_10 :
    m9t08_07bba_odBoxOk 12
      ⟨115, 116, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_11 :
    m9t08_07bba_odBoxOk 12
      ⟨116, 117, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_12 :
    m9t08_07bba_odBoxOk 12
      ⟨117, 118, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_13 :
    m9t08_07bba_odBoxOk 12
      ⟨118, 119, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_14 :
    m9t08_07bba_odBoxOk 12
      ⟨119, 120, 8, 46, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_15 :
    m9t08_07bba_odBoxOk 12
      ⟨120, 121, 8, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_16 :
    m9t08_07bba_odBoxOk 12
      ⟨121, 122, 8, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_17 :
    m9t08_07bba_odBoxOk 12
      ⟨61, 62, 4, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_18 :
    m9t08_07bba_odBoxOk 12
      ⟨62, 63, 4, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_19 :
    m9t08_07bba_odBoxOk 12
      ⟨63, 64, 4, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_20 :
    m9t08_07bba_odBoxOk 12
      ⟨64, 65, 4, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_21 :
    m9t08_07bba_odBoxOk 12
      ⟨65, 66, 4, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_22 :
    m9t08_07bba_odBoxOk 12
      ⟨66, 67, 4, 44, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_23 :
    m9t08_07bba_odBoxOk 12
      ⟨67, 68, 4, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_24 :
    m9t08_07bba_odBoxOk 12
      ⟨68, 69, 4, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_25 :
    m9t08_07bba_odBoxOk 12
      ⟨69, 70, 4, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_26 :
    m9t08_07bba_odBoxOk 12
      ⟨70, 71, 4, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_27 :
    m9t08_07bba_odBoxOk 12
      ⟨71, 72, 4, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_28 :
    m9t08_07bba_odBoxOk 12
      ⟨72, 73, 4, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_29 :
    m9t08_07bba_odBoxOk 12
      ⟨73, 74, 4, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_30 :
    m9t08_07bba_odBoxOk 12
      ⟨74, 75, 4, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_31 :
    m9t08_07bba_odBoxOk 12
      ⟨75, 77, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_32 :
    m9t08_07bba_odBoxOk 12
      ⟨77, 79, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_33 :
    m9t08_07bba_odBoxOk 12
      ⟨79, 81, 4, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_34 :
    m9t08_07bba_odBoxOk 12
      ⟨81, 83, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_35 :
    m9t08_07bba_odBoxOk 12
      ⟨83, 85, 4, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_36 :
    m9t08_07bba_odBoxOk 12
      ⟨85, 87, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_37 :
    m9t08_07bba_odBoxOk 12
      ⟨87, 89, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_38 :
    m9t08_07bba_odBoxOk 12
      ⟨89, 91, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_39 :
    m9t08_07bba_odBoxOk 12
      ⟨91, 93, 4, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_40 :
    m9t08_07bba_odBoxOk 12
      ⟨93, 95, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_41 :
    m9t08_07bba_odBoxOk 12
      ⟨95, 97, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_42 :
    m9t08_07bba_odBoxOk 12
      ⟨97, 99, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_43 :
    m9t08_07bba_odBoxOk 12
      ⟨99, 101, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_44 :
    m9t08_07bba_odBoxOk 12
      ⟨101, 103, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_45 :
    m9t08_07bba_odBoxOk 12
      ⟨103, 107, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_46 :
    m9t08_07bba_odBoxOk 12
      ⟨107, 111, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_47 :
    m9t08_07bba_odBoxOk 12
      ⟨111, 115, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_48 :
    m9t08_07bba_odBoxOk 12
      ⟨115, 119, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_49 :
    m9t08_07bba_odBoxOk 12
      ⟨119, 123, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_50 :
    m9t08_07bba_odBoxOk 12
      ⟨123, 127, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_51 :
    m9t08_07bba_odBoxOk 12
      ⟨127, 131, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_52 :
    m9t08_07bba_odBoxOk 12
      ⟨131, 135, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_53 :
    m9t08_07bba_odBoxOk 12
      ⟨135, 139, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_54 :
    m9t08_07bba_odBoxOk 12
      ⟨139, 143, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_55 :
    m9t08_07bba_odBoxOk 12
      ⟨143, 147, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_56 :
    m9t08_07bba_odBoxOk 12
      ⟨147, 151, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_57 :
    m9t08_07bba_odBoxOk 12
      ⟨151, 155, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_58 :
    m9t08_07bba_odBoxOk 12
      ⟨155, 159, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_59 :
    m9t08_07bba_odBoxOk 12
      ⟨159, 163, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_60 :
    m9t08_07bba_odBoxOk 12
      ⟨163, 167, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_61 :
    m9t08_07bba_odBoxOk 12
      ⟨167, 171, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_62 :
    m9t08_07bba_odBoxOk 12
      ⟨171, 179, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_63 :
    m9t08_07bba_odBoxOk 12
      ⟨179, 187, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_64 :
    m9t08_07bba_odBoxOk 12
      ⟨187, 195, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_65 :
    m9t08_07bba_odBoxOk 12
      ⟨195, 203, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_66 :
    m9t08_07bba_odBoxOk 12
      ⟨203, 211, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_67 :
    m9t08_07bba_odBoxOk 12
      ⟨211, 219, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_68 :
    m9t08_07bba_odBoxOk 12
      ⟨219, 227, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_69 :
    m9t08_07bba_odBoxOk 12
      ⟨454, 467, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07bba_od12_70 :
    m9t08_07bba_odBoxOk 12
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t08_07bba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07bba_pPos m9t08_07bba_pNeg m9t08_07bba_pPosCol m9t08_07bba_pNegCol
      2067 2068 5598 5599 4000 12
      60 1 13 1 m9t08_07bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07bba_od12_70 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
