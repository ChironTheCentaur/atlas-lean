/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500aaaabCore

/-!
# Mixed Odd Chunk 11 for `[0.515,0.515125]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..16]` for `m9t05_00aaaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_00aaaab_od12_0 :
    m9t05_00aaaab_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_1 :
    m9t05_00aaaab_odBoxOk 12
      ⟨53, 54, 4, 35, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_2 :
    m9t05_00aaaab_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_3 :
    m9t05_00aaaab_odBoxOk 12
      ⟨109, 111, 8, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_4 :
    m9t05_00aaaab_odBoxOk 12
      ⟨111, 112, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_5 :
    m9t05_00aaaab_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_6 :
    m9t05_00aaaab_odBoxOk 12
      ⟨113, 114, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_7 :
    m9t05_00aaaab_odBoxOk 12
      ⟨114, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_8 :
    m9t05_00aaaab_odBoxOk 12
      ⟨115, 116, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_9 :
    m9t05_00aaaab_odBoxOk 12
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_10 :
    m9t05_00aaaab_odBoxOk 12
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_11 :
    m9t05_00aaaab_odBoxOk 12
      ⟨118, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_12 :
    m9t05_00aaaab_odBoxOk 12
      ⟨119, 120, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_13 :
    m9t05_00aaaab_odBoxOk 12
      ⟨120, 121, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_14 :
    m9t05_00aaaab_odBoxOk 12
      ⟨121, 122, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_15 :
    m9t05_00aaaab_odBoxOk 12
      ⟨122, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_16 :
    m9t05_00aaaab_odBoxOk 12
      ⟨123, 124, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_17 :
    m9t05_00aaaab_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_18 :
    m9t05_00aaaab_odBoxOk 12
      ⟨125, 126, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_19 :
    m9t05_00aaaab_odBoxOk 12
      ⟨63, 64, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_20 :
    m9t05_00aaaab_odBoxOk 12
      ⟨64, 65, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_21 :
    m9t05_00aaaab_odBoxOk 12
      ⟨65, 66, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_22 :
    m9t05_00aaaab_odBoxOk 12
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_23 :
    m9t05_00aaaab_odBoxOk 12
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_24 :
    m9t05_00aaaab_odBoxOk 12
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_25 :
    m9t05_00aaaab_odBoxOk 12
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_26 :
    m9t05_00aaaab_odBoxOk 12
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_27 :
    m9t05_00aaaab_odBoxOk 12
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_28 :
    m9t05_00aaaab_odBoxOk 12
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_29 :
    m9t05_00aaaab_odBoxOk 12
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_30 :
    m9t05_00aaaab_odBoxOk 12
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_31 :
    m9t05_00aaaab_odBoxOk 12
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_32 :
    m9t05_00aaaab_odBoxOk 12
      ⟨77, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_33 :
    m9t05_00aaaab_odBoxOk 12
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_34 :
    m9t05_00aaaab_odBoxOk 12
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_35 :
    m9t05_00aaaab_odBoxOk 12
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_36 :
    m9t05_00aaaab_odBoxOk 12
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_37 :
    m9t05_00aaaab_odBoxOk 12
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_38 :
    m9t05_00aaaab_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_39 :
    m9t05_00aaaab_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_40 :
    m9t05_00aaaab_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_41 :
    m9t05_00aaaab_odBoxOk 12
      ⟨95, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_42 :
    m9t05_00aaaab_odBoxOk 12
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_43 :
    m9t05_00aaaab_odBoxOk 12
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_44 :
    m9t05_00aaaab_odBoxOk 12
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_45 :
    m9t05_00aaaab_odBoxOk 12
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_46 :
    m9t05_00aaaab_odBoxOk 12
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_47 :
    m9t05_00aaaab_odBoxOk 12
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_48 :
    m9t05_00aaaab_odBoxOk 12
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_49 :
    m9t05_00aaaab_odBoxOk 12
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_50 :
    m9t05_00aaaab_odBoxOk 12
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_51 :
    m9t05_00aaaab_odBoxOk 12
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_52 :
    m9t05_00aaaab_odBoxOk 12
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_53 :
    m9t05_00aaaab_odBoxOk 12
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_54 :
    m9t05_00aaaab_odBoxOk 12
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_55 :
    m9t05_00aaaab_odBoxOk 12
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_56 :
    m9t05_00aaaab_odBoxOk 12
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_57 :
    m9t05_00aaaab_odBoxOk 12
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_58 :
    m9t05_00aaaab_odBoxOk 12
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_59 :
    m9t05_00aaaab_odBoxOk 12
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od12_60 :
    m9t05_00aaaab_odBoxOk 12
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_00aaaab_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 12
      48 1 13 1 m9t05_00aaaab_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od12_60 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_00aaaab_od13_0 :
    m9t05_00aaaab_odBoxOk 13
      ⟨112, 113, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_1 :
    m9t05_00aaaab_odBoxOk 13
      ⟨113, 114, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_2 :
    m9t05_00aaaab_odBoxOk 13
      ⟨57, 58, 4, 34, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_3 :
    m9t05_00aaaab_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_4 :
    m9t05_00aaaab_odBoxOk 13
      ⟨117, 119, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_5 :
    m9t05_00aaaab_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_6 :
    m9t05_00aaaab_odBoxOk 13
      ⟨121, 123, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_7 :
    m9t05_00aaaab_odBoxOk 13
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_8 :
    m9t05_00aaaab_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_9 :
    m9t05_00aaaab_odBoxOk 13
      ⟨127, 131, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_10 :
    m9t05_00aaaab_odBoxOk 13
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_11 :
    m9t05_00aaaab_odBoxOk 13
      ⟨135, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_12 :
    m9t05_00aaaab_odBoxOk 13
      ⟨139, 143, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_13 :
    m9t05_00aaaab_odBoxOk 13
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_14 :
    m9t05_00aaaab_odBoxOk 13
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_15 :
    m9t05_00aaaab_odBoxOk 13
      ⟨151, 159, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_16 :
    m9t05_00aaaab_odBoxOk 13
      ⟨159, 167, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_17 :
    m9t05_00aaaab_odBoxOk 13
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_18 :
    m9t05_00aaaab_odBoxOk 13
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_19 :
    m9t05_00aaaab_odBoxOk 13
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_20 :
    m9t05_00aaaab_odBoxOk 13
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_21 :
    m9t05_00aaaab_odBoxOk 13
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_22 :
    m9t05_00aaaab_odBoxOk 13
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_23 :
    m9t05_00aaaab_odBoxOk 13
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_24 :
    m9t05_00aaaab_odBoxOk 13
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_25 :
    m9t05_00aaaab_odBoxOk 13
      ⟨231, 247, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_26 :
    m9t05_00aaaab_odBoxOk 13
      ⟨247, 263, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_27 :
    m9t05_00aaaab_odBoxOk 13
      ⟨263, 279, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_28 :
    m9t05_00aaaab_odBoxOk 13
      ⟨279, 295, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_29 :
    m9t05_00aaaab_odBoxOk 13
      ⟨295, 311, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_30 :
    m9t05_00aaaab_odBoxOk 13
      ⟨311, 327, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_31 :
    m9t05_00aaaab_odBoxOk 13
      ⟨327, 343, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_32 :
    m9t05_00aaaab_odBoxOk 13
      ⟨343, 359, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od13_33 :
    m9t05_00aaaab_odBoxOk 13
      ⟨359, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_00aaaab_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 13
      48 1 14 1 m9t05_00aaaab_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od13_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_00aaaab_od14_0 :
    m9t05_00aaaab_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_1 :
    m9t05_00aaaab_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_2 :
    m9t05_00aaaab_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_3 :
    m9t05_00aaaab_odBoxOk 14
      ⟨63, 64, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_4 :
    m9t05_00aaaab_odBoxOk 14
      ⟨64, 65, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_5 :
    m9t05_00aaaab_odBoxOk 14
      ⟨65, 66, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_6 :
    m9t05_00aaaab_odBoxOk 14
      ⟨66, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_7 :
    m9t05_00aaaab_odBoxOk 14
      ⟨67, 68, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_8 :
    m9t05_00aaaab_odBoxOk 14
      ⟨68, 69, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_9 :
    m9t05_00aaaab_odBoxOk 14
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_10 :
    m9t05_00aaaab_odBoxOk 14
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_11 :
    m9t05_00aaaab_odBoxOk 14
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_12 :
    m9t05_00aaaab_odBoxOk 14
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_13 :
    m9t05_00aaaab_odBoxOk 14
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_14 :
    m9t05_00aaaab_odBoxOk 14
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_15 :
    m9t05_00aaaab_odBoxOk 14
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_16 :
    m9t05_00aaaab_odBoxOk 14
      ⟨76, 77, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_17 :
    m9t05_00aaaab_odBoxOk 14
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_18 :
    m9t05_00aaaab_odBoxOk 14
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_19 :
    m9t05_00aaaab_odBoxOk 14
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_20 :
    m9t05_00aaaab_odBoxOk 14
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_21 :
    m9t05_00aaaab_odBoxOk 14
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_22 :
    m9t05_00aaaab_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_23 :
    m9t05_00aaaab_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_24 :
    m9t05_00aaaab_odBoxOk 14
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_25 :
    m9t05_00aaaab_odBoxOk 14
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_26 :
    m9t05_00aaaab_odBoxOk 14
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_27 :
    m9t05_00aaaab_odBoxOk 14
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_28 :
    m9t05_00aaaab_odBoxOk 14
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_29 :
    m9t05_00aaaab_odBoxOk 14
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_30 :
    m9t05_00aaaab_odBoxOk 14
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_31 :
    m9t05_00aaaab_odBoxOk 14
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_32 :
    m9t05_00aaaab_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_33 :
    m9t05_00aaaab_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_34 :
    m9t05_00aaaab_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_35 :
    m9t05_00aaaab_odBoxOk 14
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_36 :
    m9t05_00aaaab_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_37 :
    m9t05_00aaaab_odBoxOk 14
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_38 :
    m9t05_00aaaab_odBoxOk 14
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_39 :
    m9t05_00aaaab_odBoxOk 14
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_40 :
    m9t05_00aaaab_odBoxOk 14
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_41 :
    m9t05_00aaaab_odBoxOk 14
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_42 :
    m9t05_00aaaab_odBoxOk 14
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_43 :
    m9t05_00aaaab_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_44 :
    m9t05_00aaaab_odBoxOk 14
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_45 :
    m9t05_00aaaab_odBoxOk 14
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_46 :
    m9t05_00aaaab_odBoxOk 14
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od14_47 :
    m9t05_00aaaab_odBoxOk 14
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_00aaaab_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 14
      48 1 15 1 m9t05_00aaaab_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od14_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_00aaaab_od15_0 :
    m9t05_00aaaab_odBoxOk 15
      ⟨64, 65, 4, 32, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_1 :
    m9t05_00aaaab_odBoxOk 15
      ⟨65, 66, 4, 32, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_2 :
    m9t05_00aaaab_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_3 :
    m9t05_00aaaab_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_4 :
    m9t05_00aaaab_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_5 :
    m9t05_00aaaab_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_6 :
    m9t05_00aaaab_odBoxOk 15
      ⟨35, 36, 2, 31, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_7 :
    m9t05_00aaaab_odBoxOk 15
      ⟨36, 37, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_8 :
    m9t05_00aaaab_odBoxOk 15
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_9 :
    m9t05_00aaaab_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_10 :
    m9t05_00aaaab_odBoxOk 15
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_11 :
    m9t05_00aaaab_odBoxOk 15
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_12 :
    m9t05_00aaaab_odBoxOk 15
      ⟨41, 43, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_13 :
    m9t05_00aaaab_odBoxOk 15
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_14 :
    m9t05_00aaaab_odBoxOk 15
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_15 :
    m9t05_00aaaab_odBoxOk 15
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_16 :
    m9t05_00aaaab_odBoxOk 15
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_17 :
    m9t05_00aaaab_odBoxOk 15
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_18 :
    m9t05_00aaaab_odBoxOk 15
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_19 :
    m9t05_00aaaab_odBoxOk 15
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_20 :
    m9t05_00aaaab_odBoxOk 15
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_21 :
    m9t05_00aaaab_odBoxOk 15
      ⟨59, 63, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_22 :
    m9t05_00aaaab_odBoxOk 15
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_23 :
    m9t05_00aaaab_odBoxOk 15
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_24 :
    m9t05_00aaaab_odBoxOk 15
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_25 :
    m9t05_00aaaab_odBoxOk 15
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_26 :
    m9t05_00aaaab_odBoxOk 15
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_27 :
    m9t05_00aaaab_odBoxOk 15
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_28 :
    m9t05_00aaaab_odBoxOk 15
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od15_29 :
    m9t05_00aaaab_odBoxOk 15
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_00aaaab_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 15
      48 1 16 1 m9t05_00aaaab_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od15_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_00aaaab_od16_0 :
    m9t05_00aaaab_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_1 :
    m9t05_00aaaab_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_2 :
    m9t05_00aaaab_odBoxOk 16
      ⟨70, 71, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_3 :
    m9t05_00aaaab_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_4 :
    m9t05_00aaaab_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_5 :
    m9t05_00aaaab_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_6 :
    m9t05_00aaaab_odBoxOk 16
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_7 :
    m9t05_00aaaab_odBoxOk 16
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_8 :
    m9t05_00aaaab_odBoxOk 16
      ⟨76, 77, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_9 :
    m9t05_00aaaab_odBoxOk 16
      ⟨77, 78, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_10 :
    m9t05_00aaaab_odBoxOk 16
      ⟨78, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_11 :
    m9t05_00aaaab_odBoxOk 16
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_12 :
    m9t05_00aaaab_odBoxOk 16
      ⟨80, 81, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_13 :
    m9t05_00aaaab_odBoxOk 16
      ⟨81, 82, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_14 :
    m9t05_00aaaab_odBoxOk 16
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_15 :
    m9t05_00aaaab_odBoxOk 16
      ⟨83, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_16 :
    m9t05_00aaaab_odBoxOk 16
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_17 :
    m9t05_00aaaab_odBoxOk 16
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_18 :
    m9t05_00aaaab_odBoxOk 16
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_19 :
    m9t05_00aaaab_odBoxOk 16
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_20 :
    m9t05_00aaaab_odBoxOk 16
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_21 :
    m9t05_00aaaab_odBoxOk 16
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_22 :
    m9t05_00aaaab_odBoxOk 16
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_23 :
    m9t05_00aaaab_odBoxOk 16
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_24 :
    m9t05_00aaaab_odBoxOk 16
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_25 :
    m9t05_00aaaab_odBoxOk 16
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_26 :
    m9t05_00aaaab_odBoxOk 16
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_27 :
    m9t05_00aaaab_odBoxOk 16
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_28 :
    m9t05_00aaaab_odBoxOk 16
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_29 :
    m9t05_00aaaab_odBoxOk 16
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_30 :
    m9t05_00aaaab_odBoxOk 16
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_31 :
    m9t05_00aaaab_odBoxOk 16
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_32 :
    m9t05_00aaaab_odBoxOk 16
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_33 :
    m9t05_00aaaab_odBoxOk 16
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_34 :
    m9t05_00aaaab_odBoxOk 16
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_35 :
    m9t05_00aaaab_odBoxOk 16
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_36 :
    m9t05_00aaaab_odBoxOk 16
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_37 :
    m9t05_00aaaab_odBoxOk 16
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_38 :
    m9t05_00aaaab_odBoxOk 16
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_39 :
    m9t05_00aaaab_odBoxOk 16
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_40 :
    m9t05_00aaaab_odBoxOk 16
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_41 :
    m9t05_00aaaab_odBoxOk 16
      ⟨354, 369, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od16_42 :
    m9t05_00aaaab_odBoxOk 16
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_00aaaab_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 16
      48 1 17 1 m9t05_00aaaab_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od16_42 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
