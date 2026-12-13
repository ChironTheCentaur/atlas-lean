/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01bbCore

/-!
# Mixed Odd Chunk 11 for `[0.51805,0.5184]x[1.38775,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..15]` for `b5bm_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01bb_od12_0 :
    b5bm_01bb_odBoxOk 12
      ⟨104, 105, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_1 :
    b5bm_01bb_odBoxOk 12
      ⟨105, 106, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_2 :
    b5bm_01bb_odBoxOk 12
      ⟨106, 107, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_3 :
    b5bm_01bb_odBoxOk 12
      ⟨107, 108, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_4 :
    b5bm_01bb_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_5 :
    b5bm_01bb_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_6 :
    b5bm_01bb_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_7 :
    b5bm_01bb_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_8 :
    b5bm_01bb_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_9 :
    b5bm_01bb_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_10 :
    b5bm_01bb_odBoxOk 12
      ⟨114, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_11 :
    b5bm_01bb_odBoxOk 12
      ⟨115, 117, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_12 :
    b5bm_01bb_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_13 :
    b5bm_01bb_odBoxOk 12
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_14 :
    b5bm_01bb_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_15 :
    b5bm_01bb_odBoxOk 12
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_16 :
    b5bm_01bb_odBoxOk 12
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_17 :
    b5bm_01bb_odBoxOk 12
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_18 :
    b5bm_01bb_odBoxOk 12
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_19 :
    b5bm_01bb_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_20 :
    b5bm_01bb_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_21 :
    b5bm_01bb_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_22 :
    b5bm_01bb_odBoxOk 12
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_23 :
    b5bm_01bb_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_24 :
    b5bm_01bb_odBoxOk 12
      ⟨141, 145, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_25 :
    b5bm_01bb_odBoxOk 12
      ⟨145, 149, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_26 :
    b5bm_01bb_odBoxOk 12
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_27 :
    b5bm_01bb_odBoxOk 12
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_28 :
    b5bm_01bb_odBoxOk 12
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_29 :
    b5bm_01bb_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_30 :
    b5bm_01bb_odBoxOk 12
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_31 :
    b5bm_01bb_odBoxOk 12
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_32 :
    b5bm_01bb_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_33 :
    b5bm_01bb_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_34 :
    b5bm_01bb_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_35 :
    b5bm_01bb_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_36 :
    b5bm_01bb_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_37 :
    b5bm_01bb_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_38 :
    b5bm_01bb_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_39 :
    b5bm_01bb_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_40 :
    b5bm_01bb_odBoxOk 12
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_41 :
    b5bm_01bb_odBoxOk 12
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_42 :
    b5bm_01bb_odBoxOk 12
      ⟨213, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_43 :
    b5bm_01bb_odBoxOk 12
      ⟨217, 221, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_44 :
    b5bm_01bb_odBoxOk 12
      ⟨221, 229, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_45 :
    b5bm_01bb_odBoxOk 12
      ⟨229, 237, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_46 :
    b5bm_01bb_odBoxOk 12
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_47 :
    b5bm_01bb_odBoxOk 12
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_48 :
    b5bm_01bb_odBoxOk 12
      ⟨253, 261, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_49 :
    b5bm_01bb_odBoxOk 12
      ⟨261, 269, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_50 :
    b5bm_01bb_odBoxOk 12
      ⟨269, 277, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_51 :
    b5bm_01bb_odBoxOk 12
      ⟨277, 285, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_52 :
    b5bm_01bb_odBoxOk 12
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_53 :
    b5bm_01bb_odBoxOk 12
      ⟨293, 301, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_54 :
    b5bm_01bb_odBoxOk 12
      ⟨301, 309, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_55 :
    b5bm_01bb_odBoxOk 12
      ⟨309, 317, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_56 :
    b5bm_01bb_odBoxOk 12
      ⟨317, 325, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_57 :
    b5bm_01bb_odBoxOk 12
      ⟨325, 333, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_58 :
    b5bm_01bb_odBoxOk 12
      ⟨333, 341, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_59 :
    b5bm_01bb_odBoxOk 12
      ⟨341, 349, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_60 :
    b5bm_01bb_odBoxOk 12
      ⟨349, 357, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_61 :
    b5bm_01bb_odBoxOk 12
      ⟨357, 365, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_62 :
    b5bm_01bb_odBoxOk 12
      ⟨365, 381, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od12_63 :
    b5bm_01bb_odBoxOk 12
      ⟨381, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 12
      48 1 13 1 b5bm_01bb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od12_63 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od13_0 :
    b5bm_01bb_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_1 :
    b5bm_01bb_odBoxOk 13
      ⟨114, 115, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_2 :
    b5bm_01bb_odBoxOk 13
      ⟨115, 116, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_3 :
    b5bm_01bb_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_4 :
    b5bm_01bb_odBoxOk 13
      ⟨117, 119, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_5 :
    b5bm_01bb_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_6 :
    b5bm_01bb_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_7 :
    b5bm_01bb_odBoxOk 13
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_8 :
    b5bm_01bb_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_9 :
    b5bm_01bb_odBoxOk 13
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_10 :
    b5bm_01bb_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_11 :
    b5bm_01bb_odBoxOk 13
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_12 :
    b5bm_01bb_odBoxOk 13
      ⟨133, 137, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_13 :
    b5bm_01bb_odBoxOk 13
      ⟨137, 141, 8, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_14 :
    b5bm_01bb_odBoxOk 13
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_15 :
    b5bm_01bb_odBoxOk 13
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_16 :
    b5bm_01bb_odBoxOk 13
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_17 :
    b5bm_01bb_odBoxOk 13
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_18 :
    b5bm_01bb_odBoxOk 13
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_19 :
    b5bm_01bb_odBoxOk 13
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_20 :
    b5bm_01bb_odBoxOk 13
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_21 :
    b5bm_01bb_odBoxOk 13
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_22 :
    b5bm_01bb_odBoxOk 13
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_23 :
    b5bm_01bb_odBoxOk 13
      ⟨177, 185, 8, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_24 :
    b5bm_01bb_odBoxOk 13
      ⟨185, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_25 :
    b5bm_01bb_odBoxOk 13
      ⟨193, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_26 :
    b5bm_01bb_odBoxOk 13
      ⟨201, 209, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_27 :
    b5bm_01bb_odBoxOk 13
      ⟨209, 217, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_28 :
    b5bm_01bb_odBoxOk 13
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_29 :
    b5bm_01bb_odBoxOk 13
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_30 :
    b5bm_01bb_odBoxOk 13
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_31 :
    b5bm_01bb_odBoxOk 13
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_32 :
    b5bm_01bb_odBoxOk 13
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_33 :
    b5bm_01bb_odBoxOk 13
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_34 :
    b5bm_01bb_odBoxOk 13
      ⟨265, 281, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_35 :
    b5bm_01bb_odBoxOk 13
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_36 :
    b5bm_01bb_odBoxOk 13
      ⟨297, 313, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_37 :
    b5bm_01bb_odBoxOk 13
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_38 :
    b5bm_01bb_odBoxOk 13
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_39 :
    b5bm_01bb_odBoxOk 13
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od13_40 :
    b5bm_01bb_odBoxOk 13
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 13
      48 1 14 1 b5bm_01bb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od13_40 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od14_0 :
    b5bm_01bb_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_1 :
    b5bm_01bb_odBoxOk 14
      ⟨61, 62, 4, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_2 :
    b5bm_01bb_odBoxOk 14
      ⟨62, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_3 :
    b5bm_01bb_odBoxOk 14
      ⟨63, 64, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_4 :
    b5bm_01bb_odBoxOk 14
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_5 :
    b5bm_01bb_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_6 :
    b5bm_01bb_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_7 :
    b5bm_01bb_odBoxOk 14
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_8 :
    b5bm_01bb_odBoxOk 14
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_9 :
    b5bm_01bb_odBoxOk 14
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_10 :
    b5bm_01bb_odBoxOk 14
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_11 :
    b5bm_01bb_odBoxOk 14
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_12 :
    b5bm_01bb_odBoxOk 14
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_13 :
    b5bm_01bb_odBoxOk 14
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_14 :
    b5bm_01bb_odBoxOk 14
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_15 :
    b5bm_01bb_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_16 :
    b5bm_01bb_odBoxOk 14
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_17 :
    b5bm_01bb_odBoxOk 14
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_18 :
    b5bm_01bb_odBoxOk 14
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_19 :
    b5bm_01bb_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_20 :
    b5bm_01bb_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_21 :
    b5bm_01bb_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_22 :
    b5bm_01bb_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_23 :
    b5bm_01bb_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_24 :
    b5bm_01bb_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_25 :
    b5bm_01bb_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_26 :
    b5bm_01bb_odBoxOk 14
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_27 :
    b5bm_01bb_odBoxOk 14
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_28 :
    b5bm_01bb_odBoxOk 14
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_29 :
    b5bm_01bb_odBoxOk 14
      ⟨105, 107, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_30 :
    b5bm_01bb_odBoxOk 14
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_31 :
    b5bm_01bb_odBoxOk 14
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_32 :
    b5bm_01bb_odBoxOk 14
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_33 :
    b5bm_01bb_odBoxOk 14
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_34 :
    b5bm_01bb_odBoxOk 14
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_35 :
    b5bm_01bb_odBoxOk 14
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_36 :
    b5bm_01bb_odBoxOk 14
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_37 :
    b5bm_01bb_odBoxOk 14
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_38 :
    b5bm_01bb_odBoxOk 14
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_39 :
    b5bm_01bb_odBoxOk 14
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_40 :
    b5bm_01bb_odBoxOk 14
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_41 :
    b5bm_01bb_odBoxOk 14
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_42 :
    b5bm_01bb_odBoxOk 14
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_43 :
    b5bm_01bb_odBoxOk 14
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_44 :
    b5bm_01bb_odBoxOk 14
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_45 :
    b5bm_01bb_odBoxOk 14
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_46 :
    b5bm_01bb_odBoxOk 14
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_47 :
    b5bm_01bb_odBoxOk 14
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_48 :
    b5bm_01bb_odBoxOk 14
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_49 :
    b5bm_01bb_odBoxOk 14
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od14_50 :
    b5bm_01bb_odBoxOk 14
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 14
      48 1 15 1 b5bm_01bb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od14_50 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b5bm_01bb_od15_0 :
    b5bm_01bb_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_1 :
    b5bm_01bb_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_2 :
    b5bm_01bb_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_3 :
    b5bm_01bb_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_4 :
    b5bm_01bb_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_5 :
    b5bm_01bb_odBoxOk 15
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_6 :
    b5bm_01bb_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_7 :
    b5bm_01bb_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_8 :
    b5bm_01bb_odBoxOk 15
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_9 :
    b5bm_01bb_odBoxOk 15
      ⟨37, 38, 2, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_10 :
    b5bm_01bb_odBoxOk 15
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_11 :
    b5bm_01bb_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_12 :
    b5bm_01bb_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_13 :
    b5bm_01bb_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_14 :
    b5bm_01bb_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_15 :
    b5bm_01bb_odBoxOk 15
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_16 :
    b5bm_01bb_odBoxOk 15
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_17 :
    b5bm_01bb_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_18 :
    b5bm_01bb_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_19 :
    b5bm_01bb_odBoxOk 15
      ⟨47, 49, 2, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_20 :
    b5bm_01bb_odBoxOk 15
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_21 :
    b5bm_01bb_odBoxOk 15
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_22 :
    b5bm_01bb_odBoxOk 15
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_23 :
    b5bm_01bb_odBoxOk 15
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_24 :
    b5bm_01bb_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_25 :
    b5bm_01bb_odBoxOk 15
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_26 :
    b5bm_01bb_odBoxOk 15
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_27 :
    b5bm_01bb_odBoxOk 15
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_28 :
    b5bm_01bb_odBoxOk 15
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_29 :
    b5bm_01bb_odBoxOk 15
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_30 :
    b5bm_01bb_odBoxOk 15
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_31 :
    b5bm_01bb_odBoxOk 15
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_32 :
    b5bm_01bb_odBoxOk 15
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_33 :
    b5bm_01bb_odBoxOk 15
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_34 :
    b5bm_01bb_odBoxOk 15
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_35 :
    b5bm_01bb_odBoxOk 15
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od15_36 :
    b5bm_01bb_odBoxOk 15
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bm_01bb_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 15
      48 1 16 1 b5bm_01bb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od15_36 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
