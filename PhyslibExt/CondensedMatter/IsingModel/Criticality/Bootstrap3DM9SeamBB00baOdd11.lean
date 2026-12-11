/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00baCore

/-!
# Mixed Odd Chunk 11 for `[0.5165,0.517]x[1.3725,1.373]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..14]` for `m9sbb_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00ba_od12_0 :
    m9sbb_00ba_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_1 :
    m9sbb_00ba_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_2 :
    m9sbb_00ba_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_3 :
    m9sbb_00ba_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_4 :
    m9sbb_00ba_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_5 :
    m9sbb_00ba_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_6 :
    m9sbb_00ba_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_7 :
    m9sbb_00ba_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_8 :
    m9sbb_00ba_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_9 :
    m9sbb_00ba_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_10 :
    m9sbb_00ba_odBoxOk 12
      ⟨114, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_11 :
    m9sbb_00ba_odBoxOk 12
      ⟨115, 117, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_12 :
    m9sbb_00ba_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_13 :
    m9sbb_00ba_odBoxOk 12
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_14 :
    m9sbb_00ba_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_15 :
    m9sbb_00ba_odBoxOk 12
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_16 :
    m9sbb_00ba_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_17 :
    m9sbb_00ba_odBoxOk 12
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_18 :
    m9sbb_00ba_odBoxOk 12
      ⟨129, 131, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_19 :
    m9sbb_00ba_odBoxOk 12
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_20 :
    m9sbb_00ba_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_21 :
    m9sbb_00ba_odBoxOk 12
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_22 :
    m9sbb_00ba_odBoxOk 12
      ⟨137, 141, 8, 31, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_23 :
    m9sbb_00ba_odBoxOk 12
      ⟨141, 145, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_24 :
    m9sbb_00ba_odBoxOk 12
      ⟨145, 149, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_25 :
    m9sbb_00ba_odBoxOk 12
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_26 :
    m9sbb_00ba_odBoxOk 12
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_27 :
    m9sbb_00ba_odBoxOk 12
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_28 :
    m9sbb_00ba_odBoxOk 12
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_29 :
    m9sbb_00ba_odBoxOk 12
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_30 :
    m9sbb_00ba_odBoxOk 12
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_31 :
    m9sbb_00ba_odBoxOk 12
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_32 :
    m9sbb_00ba_odBoxOk 12
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_33 :
    m9sbb_00ba_odBoxOk 12
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_34 :
    m9sbb_00ba_odBoxOk 12
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_35 :
    m9sbb_00ba_odBoxOk 12
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_36 :
    m9sbb_00ba_odBoxOk 12
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_37 :
    m9sbb_00ba_odBoxOk 12
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_38 :
    m9sbb_00ba_odBoxOk 12
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_39 :
    m9sbb_00ba_odBoxOk 12
      ⟨205, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_40 :
    m9sbb_00ba_odBoxOk 12
      ⟨209, 217, 8, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_41 :
    m9sbb_00ba_odBoxOk 12
      ⟨217, 225, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_42 :
    m9sbb_00ba_odBoxOk 12
      ⟨225, 233, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_43 :
    m9sbb_00ba_odBoxOk 12
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_44 :
    m9sbb_00ba_odBoxOk 12
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_45 :
    m9sbb_00ba_odBoxOk 12
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_46 :
    m9sbb_00ba_odBoxOk 12
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_47 :
    m9sbb_00ba_odBoxOk 12
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_48 :
    m9sbb_00ba_odBoxOk 12
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_49 :
    m9sbb_00ba_odBoxOk 12
      ⟨281, 289, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_50 :
    m9sbb_00ba_odBoxOk 12
      ⟨289, 297, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_51 :
    m9sbb_00ba_odBoxOk 12
      ⟨297, 305, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_52 :
    m9sbb_00ba_odBoxOk 12
      ⟨305, 313, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_53 :
    m9sbb_00ba_odBoxOk 12
      ⟨313, 321, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_54 :
    m9sbb_00ba_odBoxOk 12
      ⟨321, 329, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_55 :
    m9sbb_00ba_odBoxOk 12
      ⟨329, 337, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_56 :
    m9sbb_00ba_odBoxOk 12
      ⟨337, 345, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_57 :
    m9sbb_00ba_odBoxOk 12
      ⟨345, 353, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_58 :
    m9sbb_00ba_odBoxOk 12
      ⟨353, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od12_59 :
    m9sbb_00ba_odBoxOk 12
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sbb_00ba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 12
      48 1 13 1 m9sbb_00ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od12_59 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sbb_00ba_od13_0 :
    m9sbb_00ba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_1 :
    m9sbb_00ba_odBoxOk 13
      ⟨114, 115, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_2 :
    m9sbb_00ba_odBoxOk 13
      ⟨115, 116, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_3 :
    m9sbb_00ba_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_4 :
    m9sbb_00ba_odBoxOk 13
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_5 :
    m9sbb_00ba_odBoxOk 13
      ⟨59, 60, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_6 :
    m9sbb_00ba_odBoxOk 13
      ⟨60, 61, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_7 :
    m9sbb_00ba_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_8 :
    m9sbb_00ba_odBoxOk 13
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_9 :
    m9sbb_00ba_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_10 :
    m9sbb_00ba_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_11 :
    m9sbb_00ba_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_12 :
    m9sbb_00ba_odBoxOk 13
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_13 :
    m9sbb_00ba_odBoxOk 13
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_14 :
    m9sbb_00ba_odBoxOk 13
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_15 :
    m9sbb_00ba_odBoxOk 13
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_16 :
    m9sbb_00ba_odBoxOk 13
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_17 :
    m9sbb_00ba_odBoxOk 13
      ⟨73, 75, 4, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_18 :
    m9sbb_00ba_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_19 :
    m9sbb_00ba_odBoxOk 13
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_20 :
    m9sbb_00ba_odBoxOk 13
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_21 :
    m9sbb_00ba_odBoxOk 13
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_22 :
    m9sbb_00ba_odBoxOk 13
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_23 :
    m9sbb_00ba_odBoxOk 13
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_24 :
    m9sbb_00ba_odBoxOk 13
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_25 :
    m9sbb_00ba_odBoxOk 13
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_26 :
    m9sbb_00ba_odBoxOk 13
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_27 :
    m9sbb_00ba_odBoxOk 13
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_28 :
    m9sbb_00ba_odBoxOk 13
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_29 :
    m9sbb_00ba_odBoxOk 13
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_30 :
    m9sbb_00ba_odBoxOk 13
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_31 :
    m9sbb_00ba_odBoxOk 13
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_32 :
    m9sbb_00ba_odBoxOk 13
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_33 :
    m9sbb_00ba_odBoxOk 13
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_34 :
    m9sbb_00ba_odBoxOk 13
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_35 :
    m9sbb_00ba_odBoxOk 13
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_36 :
    m9sbb_00ba_odBoxOk 13
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_37 :
    m9sbb_00ba_odBoxOk 13
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_38 :
    m9sbb_00ba_odBoxOk 13
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_39 :
    m9sbb_00ba_odBoxOk 13
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_40 :
    m9sbb_00ba_odBoxOk 13
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_41 :
    m9sbb_00ba_odBoxOk 13
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_42 :
    m9sbb_00ba_odBoxOk 13
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_43 :
    m9sbb_00ba_odBoxOk 13
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_44 :
    m9sbb_00ba_odBoxOk 13
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od13_45 :
    m9sbb_00ba_odBoxOk 13
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sbb_00ba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 13
      48 1 14 1 m9sbb_00ba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od13_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sbb_00ba_od14_0 :
    m9sbb_00ba_odBoxOk 14
      ⟨120, 121, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_1 :
    m9sbb_00ba_odBoxOk 14
      ⟨121, 123, 8, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_2 :
    m9sbb_00ba_odBoxOk 14
      ⟨123, 125, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_3 :
    m9sbb_00ba_odBoxOk 14
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_4 :
    m9sbb_00ba_odBoxOk 14
      ⟨127, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_5 :
    m9sbb_00ba_odBoxOk 14
      ⟨129, 131, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_6 :
    m9sbb_00ba_odBoxOk 14
      ⟨131, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_7 :
    m9sbb_00ba_odBoxOk 14
      ⟨133, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_8 :
    m9sbb_00ba_odBoxOk 14
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_9 :
    m9sbb_00ba_odBoxOk 14
      ⟨137, 139, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_10 :
    m9sbb_00ba_odBoxOk 14
      ⟨139, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_11 :
    m9sbb_00ba_odBoxOk 14
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_12 :
    m9sbb_00ba_odBoxOk 14
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_13 :
    m9sbb_00ba_odBoxOk 14
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_14 :
    m9sbb_00ba_odBoxOk 14
      ⟨151, 155, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_15 :
    m9sbb_00ba_odBoxOk 14
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_16 :
    m9sbb_00ba_odBoxOk 14
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_17 :
    m9sbb_00ba_odBoxOk 14
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_18 :
    m9sbb_00ba_odBoxOk 14
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_19 :
    m9sbb_00ba_odBoxOk 14
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_20 :
    m9sbb_00ba_odBoxOk 14
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_21 :
    m9sbb_00ba_odBoxOk 14
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_22 :
    m9sbb_00ba_odBoxOk 14
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_23 :
    m9sbb_00ba_odBoxOk 14
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_24 :
    m9sbb_00ba_odBoxOk 14
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_25 :
    m9sbb_00ba_odBoxOk 14
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_26 :
    m9sbb_00ba_odBoxOk 14
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_27 :
    m9sbb_00ba_odBoxOk 14
      ⟨203, 211, 8, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_28 :
    m9sbb_00ba_odBoxOk 14
      ⟨211, 219, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_29 :
    m9sbb_00ba_odBoxOk 14
      ⟨219, 227, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_30 :
    m9sbb_00ba_odBoxOk 14
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_31 :
    m9sbb_00ba_odBoxOk 14
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_32 :
    m9sbb_00ba_odBoxOk 14
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_33 :
    m9sbb_00ba_odBoxOk 14
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_34 :
    m9sbb_00ba_odBoxOk 14
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_35 :
    m9sbb_00ba_odBoxOk 14
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_36 :
    m9sbb_00ba_odBoxOk 14
      ⟨275, 283, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_37 :
    m9sbb_00ba_odBoxOk 14
      ⟨283, 291, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_38 :
    m9sbb_00ba_odBoxOk 14
      ⟨291, 299, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_39 :
    m9sbb_00ba_odBoxOk 14
      ⟨299, 307, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_40 :
    m9sbb_00ba_odBoxOk 14
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_41 :
    m9sbb_00ba_odBoxOk 14
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_42 :
    m9sbb_00ba_odBoxOk 14
      ⟨323, 331, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_43 :
    m9sbb_00ba_odBoxOk 14
      ⟨331, 339, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_44 :
    m9sbb_00ba_odBoxOk 14
      ⟨339, 347, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_45 :
    m9sbb_00ba_odBoxOk 14
      ⟨347, 355, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_46 :
    m9sbb_00ba_odBoxOk 14
      ⟨355, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od14_47 :
    m9sbb_00ba_odBoxOk 14
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sbb_00ba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 14
      48 1 15 1 m9sbb_00ba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od14_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
