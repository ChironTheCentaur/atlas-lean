/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbbCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b3b_09bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbbb_od6_0 :
    b3b_09bbbbb_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_1 :
    b3b_09bbbbb_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_2 :
    b3b_09bbbbb_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_3 :
    b3b_09bbbbb_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_4 :
    b3b_09bbbbb_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_5 :
    b3b_09bbbbb_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_6 :
    b3b_09bbbbb_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_7 :
    b3b_09bbbbb_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_8 :
    b3b_09bbbbb_odBoxOk 6
      ⟨235, 236, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_9 :
    b3b_09bbbbb_odBoxOk 6
      ⟨472, 473, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_10 :
    b3b_09bbbbb_odBoxOk 6
      ⟨473, 474, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_11 :
    b3b_09bbbbb_odBoxOk 6
      ⟨474, 475, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_12 :
    b3b_09bbbbb_odBoxOk 6
      ⟨475, 476, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_13 :
    b3b_09bbbbb_odBoxOk 6
      ⟨476, 477, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_14 :
    b3b_09bbbbb_odBoxOk 6
      ⟨477, 478, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_15 :
    b3b_09bbbbb_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_16 :
    b3b_09bbbbb_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_17 :
    b3b_09bbbbb_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_18 :
    b3b_09bbbbb_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_19 :
    b3b_09bbbbb_odBoxOk 6
      ⟨241, 242, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_20 :
    b3b_09bbbbb_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_21 :
    b3b_09bbbbb_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_22 :
    b3b_09bbbbb_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_23 :
    b3b_09bbbbb_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_24 :
    b3b_09bbbbb_odBoxOk 6
      ⟨123, 124, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_25 :
    b3b_09bbbbb_odBoxOk 6
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_26 :
    b3b_09bbbbb_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_27 :
    b3b_09bbbbb_odBoxOk 6
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_28 :
    b3b_09bbbbb_odBoxOk 6
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_29 :
    b3b_09bbbbb_odBoxOk 6
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_30 :
    b3b_09bbbbb_odBoxOk 6
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_31 :
    b3b_09bbbbb_odBoxOk 6
      ⟨65, 66, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_32 :
    b3b_09bbbbb_odBoxOk 6
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_33 :
    b3b_09bbbbb_odBoxOk 6
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_34 :
    b3b_09bbbbb_odBoxOk 6
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_35 :
    b3b_09bbbbb_odBoxOk 6
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_36 :
    b3b_09bbbbb_odBoxOk 6
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_37 :
    b3b_09bbbbb_odBoxOk 6
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_38 :
    b3b_09bbbbb_odBoxOk 6
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_39 :
    b3b_09bbbbb_odBoxOk 6
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_40 :
    b3b_09bbbbb_odBoxOk 6
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_41 :
    b3b_09bbbbb_odBoxOk 6
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_42 :
    b3b_09bbbbb_odBoxOk 6
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_43 :
    b3b_09bbbbb_odBoxOk 6
      ⟨77, 79, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_44 :
    b3b_09bbbbb_odBoxOk 6
      ⟨79, 81, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_45 :
    b3b_09bbbbb_odBoxOk 6
      ⟨81, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_46 :
    b3b_09bbbbb_odBoxOk 6
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_47 :
    b3b_09bbbbb_odBoxOk 6
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_48 :
    b3b_09bbbbb_odBoxOk 6
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_49 :
    b3b_09bbbbb_odBoxOk 6
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_50 :
    b3b_09bbbbb_odBoxOk 6
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_51 :
    b3b_09bbbbb_odBoxOk 6
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_52 :
    b3b_09bbbbb_odBoxOk 6
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_53 :
    b3b_09bbbbb_odBoxOk 6
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_54 :
    b3b_09bbbbb_odBoxOk 6
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_55 :
    b3b_09bbbbb_odBoxOk 6
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_56 :
    b3b_09bbbbb_odBoxOk 6
      ⟨103, 107, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_57 :
    b3b_09bbbbb_odBoxOk 6
      ⟨107, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_58 :
    b3b_09bbbbb_odBoxOk 6
      ⟨111, 115, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_59 :
    b3b_09bbbbb_odBoxOk 6
      ⟨115, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_60 :
    b3b_09bbbbb_odBoxOk 6
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_61 :
    b3b_09bbbbb_odBoxOk 6
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_62 :
    b3b_09bbbbb_odBoxOk 6
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_63 :
    b3b_09bbbbb_odBoxOk 6
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_64 :
    b3b_09bbbbb_odBoxOk 6
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_65 :
    b3b_09bbbbb_odBoxOk 6
      ⟨139, 147, 8, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_66 :
    b3b_09bbbbb_odBoxOk 6
      ⟨147, 155, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_67 :
    b3b_09bbbbb_odBoxOk 6
      ⟨155, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_68 :
    b3b_09bbbbb_odBoxOk 6
      ⟨163, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_69 :
    b3b_09bbbbb_odBoxOk 6
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_70 :
    b3b_09bbbbb_odBoxOk 6
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_71 :
    b3b_09bbbbb_odBoxOk 6
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_72 :
    b3b_09bbbbb_odBoxOk 6
      ⟨195, 211, 8, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_73 :
    b3b_09bbbbb_odBoxOk 6
      ⟨211, 227, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_74 :
    b3b_09bbbbb_odBoxOk 6
      ⟨227, 243, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_75 :
    b3b_09bbbbb_odBoxOk 6
      ⟨243, 259, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_76 :
    b3b_09bbbbb_odBoxOk 6
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_77 :
    b3b_09bbbbb_odBoxOk 6
      ⟨275, 291, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_78 :
    b3b_09bbbbb_odBoxOk 6
      ⟨291, 307, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_79 :
    b3b_09bbbbb_odBoxOk 6
      ⟨307, 323, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_80 :
    b3b_09bbbbb_odBoxOk 6
      ⟨323, 355, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_81 :
    b3b_09bbbbb_odBoxOk 6
      ⟨355, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 6
      48 1
      119 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 6
      48 1
      7 1 (b3b_09bbbbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_59 <|
  hr
private theorem b3b_09bbbbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 6
      48 1
      119 8 b3b_09bbbbb_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od6_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbbbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 6
      48 1
      7 1 b3b_09bbbbb_od6_boxes = true :=
  b3b_09bbbbb_od6_ok_s0 <|
  b3b_09bbbbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
