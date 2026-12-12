/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B05bbCore

/-!
# Mixed Odd Chunk 9 for `[0.517,0.5184]x[1.2945,1.296]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b3b_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_05bb_od9_0 :
    b3b_05bb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_1 :
    b3b_05bb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_2 :
    b3b_05bb_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_3 :
    b3b_05bb_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_4 :
    b3b_05bb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_5 :
    b3b_05bb_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_6 :
    b3b_05bb_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_7 :
    b3b_05bb_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_8 :
    b3b_05bb_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_9 :
    b3b_05bb_odBoxOk 9
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_10 :
    b3b_05bb_odBoxOk 9
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_11 :
    b3b_05bb_odBoxOk 9
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_12 :
    b3b_05bb_odBoxOk 9
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_13 :
    b3b_05bb_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_14 :
    b3b_05bb_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_15 :
    b3b_05bb_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_16 :
    b3b_05bb_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_17 :
    b3b_05bb_odBoxOk 9
      ⟨177, 179, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_18 :
    b3b_05bb_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_19 :
    b3b_05bb_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_20 :
    b3b_05bb_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_21 :
    b3b_05bb_odBoxOk 9
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_22 :
    b3b_05bb_odBoxOk 9
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_23 :
    b3b_05bb_odBoxOk 9
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_24 :
    b3b_05bb_odBoxOk 9
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_25 :
    b3b_05bb_odBoxOk 9
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_26 :
    b3b_05bb_odBoxOk 9
      ⟨195, 199, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_27 :
    b3b_05bb_odBoxOk 9
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_28 :
    b3b_05bb_odBoxOk 9
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_29 :
    b3b_05bb_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_30 :
    b3b_05bb_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_31 :
    b3b_05bb_odBoxOk 9
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_32 :
    b3b_05bb_odBoxOk 9
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_33 :
    b3b_05bb_odBoxOk 9
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_34 :
    b3b_05bb_odBoxOk 9
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_35 :
    b3b_05bb_odBoxOk 9
      ⟨231, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_36 :
    b3b_05bb_odBoxOk 9
      ⟨235, 239, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_37 :
    b3b_05bb_odBoxOk 9
      ⟨239, 247, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_38 :
    b3b_05bb_odBoxOk 9
      ⟨247, 255, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_39 :
    b3b_05bb_odBoxOk 9
      ⟨255, 263, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_40 :
    b3b_05bb_odBoxOk 9
      ⟨263, 271, 16, 32, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_41 :
    b3b_05bb_odBoxOk 9
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_42 :
    b3b_05bb_odBoxOk 9
      ⟨279, 287, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_43 :
    b3b_05bb_odBoxOk 9
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_44 :
    b3b_05bb_odBoxOk 9
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_45 :
    b3b_05bb_odBoxOk 9
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_46 :
    b3b_05bb_odBoxOk 9
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_47 :
    b3b_05bb_odBoxOk 9
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_48 :
    b3b_05bb_odBoxOk 9
      ⟨327, 335, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_49 :
    b3b_05bb_odBoxOk 9
      ⟨335, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_50 :
    b3b_05bb_odBoxOk 9
      ⟨343, 359, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_51 :
    b3b_05bb_odBoxOk 9
      ⟨359, 375, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_52 :
    b3b_05bb_odBoxOk 9
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_53 :
    b3b_05bb_odBoxOk 9
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_54 :
    b3b_05bb_odBoxOk 9
      ⟨407, 423, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_55 :
    b3b_05bb_odBoxOk 9
      ⟨423, 439, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_56 :
    b3b_05bb_odBoxOk 9
      ⟨439, 455, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_57 :
    b3b_05bb_odBoxOk 9
      ⟨455, 471, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_58 :
    b3b_05bb_odBoxOk 9
      ⟨471, 487, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_59 :
    b3b_05bb_odBoxOk 9
      ⟨487, 503, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_60 :
    b3b_05bb_odBoxOk 9
      ⟨503, 519, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_61 :
    b3b_05bb_odBoxOk 9
      ⟨519, 535, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_62 :
    b3b_05bb_odBoxOk 9
      ⟨535, 551, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_63 :
    b3b_05bb_odBoxOk 9
      ⟨551, 583, 16, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_64 :
    b3b_05bb_odBoxOk 9
      ⟨583, 615, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_65 :
    b3b_05bb_odBoxOk 9
      ⟨615, 647, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_66 :
    b3b_05bb_odBoxOk 9
      ⟨647, 679, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_67 :
    b3b_05bb_odBoxOk 9
      ⟨679, 711, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_68 :
    b3b_05bb_odBoxOk 9
      ⟨1422, 1479, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_05bb_od9_69 :
    b3b_05bb_odBoxOk 9
      ⟨1479, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_05bb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_05bb_pPos b3b_05bb_pNeg b3b_05bb_pPosCol b3b_05bb_pNegCol
      5170 5184 12945 12960 10000 9
      48 1 10 1 b3b_05bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_05bb_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
