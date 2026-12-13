/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03aCore

/-!
# Mixed Odd Chunk 12 for `[0.51735,0.517525]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [12..13]` for `b6r2a_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_03a_od12_0 :
    b6r2a_03a_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_1 :
    b6r2a_03a_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_2 :
    b6r2a_03a_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_3 :
    b6r2a_03a_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_4 :
    b6r2a_03a_odBoxOk 12
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_5 :
    b6r2a_03a_odBoxOk 12
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_6 :
    b6r2a_03a_odBoxOk 12
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_7 :
    b6r2a_03a_odBoxOk 12
      ⟨111, 112, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_8 :
    b6r2a_03a_odBoxOk 12
      ⟨112, 113, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_9 :
    b6r2a_03a_odBoxOk 12
      ⟨113, 114, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_10 :
    b6r2a_03a_odBoxOk 12
      ⟨114, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_11 :
    b6r2a_03a_odBoxOk 12
      ⟨115, 116, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_12 :
    b6r2a_03a_odBoxOk 12
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_13 :
    b6r2a_03a_odBoxOk 12
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_14 :
    b6r2a_03a_odBoxOk 12
      ⟨118, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_15 :
    b6r2a_03a_odBoxOk 12
      ⟨119, 120, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_16 :
    b6r2a_03a_odBoxOk 12
      ⟨120, 121, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_17 :
    b6r2a_03a_odBoxOk 12
      ⟨121, 122, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_18 :
    b6r2a_03a_odBoxOk 12
      ⟨122, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_19 :
    b6r2a_03a_odBoxOk 12
      ⟨123, 124, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_20 :
    b6r2a_03a_odBoxOk 12
      ⟨124, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_21 :
    b6r2a_03a_odBoxOk 12
      ⟨125, 126, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_22 :
    b6r2a_03a_odBoxOk 12
      ⟨126, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_23 :
    b6r2a_03a_odBoxOk 12
      ⟨127, 128, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_24 :
    b6r2a_03a_odBoxOk 12
      ⟨128, 129, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_25 :
    b6r2a_03a_odBoxOk 12
      ⟨129, 130, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_26 :
    b6r2a_03a_odBoxOk 12
      ⟨65, 66, 4, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_27 :
    b6r2a_03a_odBoxOk 12
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_28 :
    b6r2a_03a_odBoxOk 12
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_29 :
    b6r2a_03a_odBoxOk 12
      ⟨68, 69, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_30 :
    b6r2a_03a_odBoxOk 12
      ⟨69, 70, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_31 :
    b6r2a_03a_odBoxOk 12
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_32 :
    b6r2a_03a_odBoxOk 12
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_33 :
    b6r2a_03a_odBoxOk 12
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_34 :
    b6r2a_03a_odBoxOk 12
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_35 :
    b6r2a_03a_odBoxOk 12
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_36 :
    b6r2a_03a_odBoxOk 12
      ⟨75, 76, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_37 :
    b6r2a_03a_odBoxOk 12
      ⟨76, 77, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_38 :
    b6r2a_03a_odBoxOk 12
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_39 :
    b6r2a_03a_odBoxOk 12
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_40 :
    b6r2a_03a_odBoxOk 12
      ⟨79, 81, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_41 :
    b6r2a_03a_odBoxOk 12
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_42 :
    b6r2a_03a_odBoxOk 12
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_43 :
    b6r2a_03a_odBoxOk 12
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_44 :
    b6r2a_03a_odBoxOk 12
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_45 :
    b6r2a_03a_odBoxOk 12
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_46 :
    b6r2a_03a_odBoxOk 12
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_47 :
    b6r2a_03a_odBoxOk 12
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_48 :
    b6r2a_03a_odBoxOk 12
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_49 :
    b6r2a_03a_odBoxOk 12
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_50 :
    b6r2a_03a_odBoxOk 12
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_51 :
    b6r2a_03a_odBoxOk 12
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_52 :
    b6r2a_03a_odBoxOk 12
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_53 :
    b6r2a_03a_odBoxOk 12
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_54 :
    b6r2a_03a_odBoxOk 12
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_55 :
    b6r2a_03a_odBoxOk 12
      ⟨109, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_56 :
    b6r2a_03a_odBoxOk 12
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_57 :
    b6r2a_03a_odBoxOk 12
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_58 :
    b6r2a_03a_odBoxOk 12
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_59 :
    b6r2a_03a_odBoxOk 12
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_60 :
    b6r2a_03a_odBoxOk 12
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_61 :
    b6r2a_03a_odBoxOk 12
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_62 :
    b6r2a_03a_odBoxOk 12
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_63 :
    b6r2a_03a_odBoxOk 12
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_64 :
    b6r2a_03a_odBoxOk 12
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_65 :
    b6r2a_03a_odBoxOk 12
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_66 :
    b6r2a_03a_odBoxOk 12
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_67 :
    b6r2a_03a_odBoxOk 12
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_68 :
    b6r2a_03a_odBoxOk 12
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_69 :
    b6r2a_03a_odBoxOk 12
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_70 :
    b6r2a_03a_odBoxOk 12
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_71 :
    b6r2a_03a_odBoxOk 12
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_72 :
    b6r2a_03a_odBoxOk 12
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od12_73 :
    b6r2a_03a_odBoxOk 12
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_03a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_pPos b6r2a_03a_pNeg b6r2a_03a_pPosCol b6r2a_03a_pNegCol
      20694 20701 55920 55940 40000 12
      48 1 13 1 b6r2a_03a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od12_73 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2a_03a_od13_0 :
    b6r2a_03a_odBoxOk 13
      ⟨112, 113, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_1 :
    b6r2a_03a_odBoxOk 13
      ⟨113, 114, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_2 :
    b6r2a_03a_odBoxOk 13
      ⟨114, 115, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_3 :
    b6r2a_03a_odBoxOk 13
      ⟨115, 116, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_4 :
    b6r2a_03a_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_5 :
    b6r2a_03a_odBoxOk 13
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_6 :
    b6r2a_03a_odBoxOk 13
      ⟨118, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_7 :
    b6r2a_03a_odBoxOk 13
      ⟨119, 120, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_8 :
    b6r2a_03a_odBoxOk 13
      ⟨120, 121, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_9 :
    b6r2a_03a_odBoxOk 13
      ⟨121, 123, 8, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_10 :
    b6r2a_03a_odBoxOk 13
      ⟨123, 125, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_11 :
    b6r2a_03a_odBoxOk 13
      ⟨125, 127, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_12 :
    b6r2a_03a_odBoxOk 13
      ⟨127, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_13 :
    b6r2a_03a_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_14 :
    b6r2a_03a_odBoxOk 13
      ⟨131, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_15 :
    b6r2a_03a_odBoxOk 13
      ⟨133, 135, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_16 :
    b6r2a_03a_odBoxOk 13
      ⟨135, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_17 :
    b6r2a_03a_odBoxOk 13
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_18 :
    b6r2a_03a_odBoxOk 13
      ⟨139, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_19 :
    b6r2a_03a_odBoxOk 13
      ⟨141, 145, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_20 :
    b6r2a_03a_odBoxOk 13
      ⟨145, 149, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_21 :
    b6r2a_03a_odBoxOk 13
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_22 :
    b6r2a_03a_odBoxOk 13
      ⟨153, 157, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_23 :
    b6r2a_03a_odBoxOk 13
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_24 :
    b6r2a_03a_odBoxOk 13
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_25 :
    b6r2a_03a_odBoxOk 13
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_26 :
    b6r2a_03a_odBoxOk 13
      ⟨169, 173, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_27 :
    b6r2a_03a_odBoxOk 13
      ⟨173, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_28 :
    b6r2a_03a_odBoxOk 13
      ⟨177, 181, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_29 :
    b6r2a_03a_odBoxOk 13
      ⟨181, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_30 :
    b6r2a_03a_odBoxOk 13
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_31 :
    b6r2a_03a_odBoxOk 13
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_32 :
    b6r2a_03a_odBoxOk 13
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_33 :
    b6r2a_03a_odBoxOk 13
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_34 :
    b6r2a_03a_odBoxOk 13
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_35 :
    b6r2a_03a_odBoxOk 13
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_36 :
    b6r2a_03a_odBoxOk 13
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_37 :
    b6r2a_03a_odBoxOk 13
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_38 :
    b6r2a_03a_odBoxOk 13
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_39 :
    b6r2a_03a_odBoxOk 13
      ⟨221, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_40 :
    b6r2a_03a_odBoxOk 13
      ⟨225, 229, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_41 :
    b6r2a_03a_odBoxOk 13
      ⟨229, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_42 :
    b6r2a_03a_odBoxOk 13
      ⟨233, 241, 8, 19, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_43 :
    b6r2a_03a_odBoxOk 13
      ⟨241, 249, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_44 :
    b6r2a_03a_odBoxOk 13
      ⟨249, 257, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_45 :
    b6r2a_03a_odBoxOk 13
      ⟨257, 265, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_46 :
    b6r2a_03a_odBoxOk 13
      ⟨265, 273, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_47 :
    b6r2a_03a_odBoxOk 13
      ⟨273, 281, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_48 :
    b6r2a_03a_odBoxOk 13
      ⟨281, 289, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_49 :
    b6r2a_03a_odBoxOk 13
      ⟨289, 297, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_50 :
    b6r2a_03a_odBoxOk 13
      ⟨297, 305, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_51 :
    b6r2a_03a_odBoxOk 13
      ⟨305, 313, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_52 :
    b6r2a_03a_odBoxOk 13
      ⟨313, 321, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_53 :
    b6r2a_03a_odBoxOk 13
      ⟨321, 329, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_54 :
    b6r2a_03a_odBoxOk 13
      ⟨329, 337, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_55 :
    b6r2a_03a_odBoxOk 13
      ⟨337, 345, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_56 :
    b6r2a_03a_odBoxOk 13
      ⟨345, 353, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_57 :
    b6r2a_03a_odBoxOk 13
      ⟨353, 361, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_58 :
    b6r2a_03a_odBoxOk 13
      ⟨361, 369, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03a_od13_59 :
    b6r2a_03a_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_03a_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03a_pPos b6r2a_03a_pNeg b6r2a_03a_pPosCol b6r2a_03a_pNegCol
      20694 20701 55920 55940 40000 13
      48 1 14 1 b6r2a_03a_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03a_od13_59 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
