/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.51735]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b3b_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbaba_od7_0 :
    b3b_09bbaba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_1 :
    b3b_09bbaba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_2 :
    b3b_09bbaba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_3 :
    b3b_09bbaba_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_4 :
    b3b_09bbaba_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_5 :
    b3b_09bbaba_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_6 :
    b3b_09bbaba_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_7 :
    b3b_09bbaba_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_8 :
    b3b_09bbaba_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_9 :
    b3b_09bbaba_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_10 :
    b3b_09bbaba_odBoxOk 7
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_11 :
    b3b_09bbaba_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_12 :
    b3b_09bbaba_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_13 :
    b3b_09bbaba_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_14 :
    b3b_09bbaba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_15 :
    b3b_09bbaba_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_16 :
    b3b_09bbaba_odBoxOk 7
      ⟨139, 140, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_17 :
    b3b_09bbaba_odBoxOk 7
      ⟨140, 141, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_18 :
    b3b_09bbaba_odBoxOk 7
      ⟨141, 142, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_19 :
    b3b_09bbaba_odBoxOk 7
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_20 :
    b3b_09bbaba_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_21 :
    b3b_09bbaba_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_22 :
    b3b_09bbaba_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_23 :
    b3b_09bbaba_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_24 :
    b3b_09bbaba_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_25 :
    b3b_09bbaba_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_26 :
    b3b_09bbaba_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_27 :
    b3b_09bbaba_odBoxOk 7
      ⟨75, 76, 8, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_28 :
    b3b_09bbaba_odBoxOk 7
      ⟨76, 77, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_29 :
    b3b_09bbaba_odBoxOk 7
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_30 :
    b3b_09bbaba_odBoxOk 7
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_31 :
    b3b_09bbaba_odBoxOk 7
      ⟨79, 80, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_32 :
    b3b_09bbaba_odBoxOk 7
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_33 :
    b3b_09bbaba_odBoxOk 7
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_34 :
    b3b_09bbaba_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_35 :
    b3b_09bbaba_odBoxOk 7
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_36 :
    b3b_09bbaba_odBoxOk 7
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_37 :
    b3b_09bbaba_odBoxOk 7
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_38 :
    b3b_09bbaba_odBoxOk 7
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_39 :
    b3b_09bbaba_odBoxOk 7
      ⟨87, 89, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_40 :
    b3b_09bbaba_odBoxOk 7
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_41 :
    b3b_09bbaba_odBoxOk 7
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_42 :
    b3b_09bbaba_odBoxOk 7
      ⟨93, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_43 :
    b3b_09bbaba_odBoxOk 7
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_44 :
    b3b_09bbaba_odBoxOk 7
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_45 :
    b3b_09bbaba_odBoxOk 7
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_46 :
    b3b_09bbaba_odBoxOk 7
      ⟨101, 103, 8, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_47 :
    b3b_09bbaba_odBoxOk 7
      ⟨103, 105, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_48 :
    b3b_09bbaba_odBoxOk 7
      ⟨105, 107, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_49 :
    b3b_09bbaba_odBoxOk 7
      ⟨107, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_50 :
    b3b_09bbaba_odBoxOk 7
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_51 :
    b3b_09bbaba_odBoxOk 7
      ⟨115, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_52 :
    b3b_09bbaba_odBoxOk 7
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_53 :
    b3b_09bbaba_odBoxOk 7
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_54 :
    b3b_09bbaba_odBoxOk 7
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_55 :
    b3b_09bbaba_odBoxOk 7
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_56 :
    b3b_09bbaba_odBoxOk 7
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_57 :
    b3b_09bbaba_odBoxOk 7
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_58 :
    b3b_09bbaba_odBoxOk 7
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_59 :
    b3b_09bbaba_odBoxOk 7
      ⟨147, 155, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_60 :
    b3b_09bbaba_odBoxOk 7
      ⟨155, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_61 :
    b3b_09bbaba_odBoxOk 7
      ⟨163, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_62 :
    b3b_09bbaba_odBoxOk 7
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_63 :
    b3b_09bbaba_odBoxOk 7
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_64 :
    b3b_09bbaba_odBoxOk 7
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_65 :
    b3b_09bbaba_odBoxOk 7
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_66 :
    b3b_09bbaba_odBoxOk 7
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_67 :
    b3b_09bbaba_odBoxOk 7
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_68 :
    b3b_09bbaba_odBoxOk 7
      ⟨219, 235, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_69 :
    b3b_09bbaba_odBoxOk 7
      ⟨235, 251, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_70 :
    b3b_09bbaba_odBoxOk 7
      ⟨251, 267, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_71 :
    b3b_09bbaba_odBoxOk 7
      ⟨267, 283, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_72 :
    b3b_09bbaba_odBoxOk 7
      ⟨283, 299, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_73 :
    b3b_09bbaba_odBoxOk 7
      ⟨299, 315, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_74 :
    b3b_09bbaba_odBoxOk 7
      ⟨315, 331, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_75 :
    b3b_09bbaba_odBoxOk 7
      ⟨331, 347, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_76 :
    b3b_09bbaba_odBoxOk 7
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od7_77 :
    b3b_09bbaba_odBoxOk 7
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 7
      48 1 8 1 b3b_09bbaba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od7_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
