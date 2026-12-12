/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_od7_0 :
    b4_00ababa_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_1 :
    b4_00ababa_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_2 :
    b4_00ababa_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_3 :
    b4_00ababa_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_4 :
    b4_00ababa_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_5 :
    b4_00ababa_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_6 :
    b4_00ababa_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_7 :
    b4_00ababa_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_8 :
    b4_00ababa_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_9 :
    b4_00ababa_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_10 :
    b4_00ababa_odBoxOk 7
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_11 :
    b4_00ababa_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_12 :
    b4_00ababa_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_13 :
    b4_00ababa_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_14 :
    b4_00ababa_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_15 :
    b4_00ababa_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_16 :
    b4_00ababa_odBoxOk 7
      ⟨139, 140, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_17 :
    b4_00ababa_odBoxOk 7
      ⟨140, 141, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_18 :
    b4_00ababa_odBoxOk 7
      ⟨141, 142, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_19 :
    b4_00ababa_odBoxOk 7
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_20 :
    b4_00ababa_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_21 :
    b4_00ababa_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_22 :
    b4_00ababa_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_23 :
    b4_00ababa_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_24 :
    b4_00ababa_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_25 :
    b4_00ababa_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_26 :
    b4_00ababa_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_27 :
    b4_00ababa_odBoxOk 7
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_28 :
    b4_00ababa_odBoxOk 7
      ⟨151, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_29 :
    b4_00ababa_odBoxOk 7
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_30 :
    b4_00ababa_odBoxOk 7
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_31 :
    b4_00ababa_odBoxOk 7
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_32 :
    b4_00ababa_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_33 :
    b4_00ababa_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_34 :
    b4_00ababa_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_35 :
    b4_00ababa_odBoxOk 7
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_36 :
    b4_00ababa_odBoxOk 7
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_37 :
    b4_00ababa_odBoxOk 7
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_38 :
    b4_00ababa_odBoxOk 7
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_39 :
    b4_00ababa_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_40 :
    b4_00ababa_odBoxOk 7
      ⟨175, 179, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_41 :
    b4_00ababa_odBoxOk 7
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_42 :
    b4_00ababa_odBoxOk 7
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_43 :
    b4_00ababa_odBoxOk 7
      ⟨187, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_44 :
    b4_00ababa_odBoxOk 7
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_45 :
    b4_00ababa_odBoxOk 7
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_46 :
    b4_00ababa_odBoxOk 7
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_47 :
    b4_00ababa_odBoxOk 7
      ⟨203, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_48 :
    b4_00ababa_odBoxOk 7
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_49 :
    b4_00ababa_odBoxOk 7
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_50 :
    b4_00ababa_odBoxOk 7
      ⟨215, 223, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_51 :
    b4_00ababa_odBoxOk 7
      ⟨223, 231, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_52 :
    b4_00ababa_odBoxOk 7
      ⟨231, 239, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_53 :
    b4_00ababa_odBoxOk 7
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_54 :
    b4_00ababa_odBoxOk 7
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_55 :
    b4_00ababa_odBoxOk 7
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_56 :
    b4_00ababa_odBoxOk 7
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_57 :
    b4_00ababa_odBoxOk 7
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_58 :
    b4_00ababa_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_59 :
    b4_00ababa_odBoxOk 7
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_60 :
    b4_00ababa_odBoxOk 7
      ⟨295, 311, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_61 :
    b4_00ababa_odBoxOk 7
      ⟨311, 327, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_62 :
    b4_00ababa_odBoxOk 7
      ⟨327, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_63 :
    b4_00ababa_odBoxOk 7
      ⟨343, 359, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_64 :
    b4_00ababa_odBoxOk 7
      ⟨359, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_65 :
    b4_00ababa_odBoxOk 7
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_66 :
    b4_00ababa_odBoxOk 7
      ⟨391, 407, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_67 :
    b4_00ababa_odBoxOk 7
      ⟨407, 423, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_68 :
    b4_00ababa_odBoxOk 7
      ⟨423, 439, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_69 :
    b4_00ababa_odBoxOk 7
      ⟨439, 471, 16, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_70 :
    b4_00ababa_odBoxOk 7
      ⟨471, 503, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_71 :
    b4_00ababa_odBoxOk 7
      ⟨503, 535, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_72 :
    b4_00ababa_odBoxOk 7
      ⟨535, 567, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_73 :
    b4_00ababa_odBoxOk 7
      ⟨567, 599, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_74 :
    b4_00ababa_odBoxOk 7
      ⟨599, 631, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_75 :
    b4_00ababa_odBoxOk 7
      ⟨631, 663, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_76 :
    b4_00ababa_odBoxOk 7
      ⟨663, 695, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_77 :
    b4_00ababa_odBoxOk 7
      ⟨695, 727, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od7_78 :
    b4_00ababa_odBoxOk 7
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 7
      48 1 8 1 b4_00ababa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od7_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
