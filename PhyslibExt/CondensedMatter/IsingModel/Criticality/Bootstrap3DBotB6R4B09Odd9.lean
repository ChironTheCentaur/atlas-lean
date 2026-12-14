/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B09Core

/-!
# Mixed Odd Chunk 9 for `[0.51805,0.5184]x[1.3994,1.3996]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6r4b_09` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_09_od9_0 :
    b6r4b_09_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_1 :
    b6r4b_09_odBoxOk 9
      ⟨161, 163, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_2 :
    b6r4b_09_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_3 :
    b6r4b_09_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_4 :
    b6r4b_09_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_5 :
    b6r4b_09_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_6 :
    b6r4b_09_odBoxOk 9
      ⟨167, 168, 16, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_7 :
    b6r4b_09_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_8 :
    b6r4b_09_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_9 :
    b6r4b_09_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_10 :
    b6r4b_09_odBoxOk 9
      ⟨677, 678, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_11 :
    b6r4b_09_odBoxOk 9
      ⟨678, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_12 :
    b6r4b_09_odBoxOk 9
      ⟨679, 680, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_13 :
    b6r4b_09_odBoxOk 9
      ⟨680, 681, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_14 :
    b6r4b_09_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_15 :
    b6r4b_09_odBoxOk 9
      ⟨341, 342, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_16 :
    b6r4b_09_odBoxOk 9
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_17 :
    b6r4b_09_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_18 :
    b6r4b_09_odBoxOk 9
      ⟨172, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_19 :
    b6r4b_09_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_20 :
    b6r4b_09_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_21 :
    b6r4b_09_odBoxOk 9
      ⟨175, 177, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_22 :
    b6r4b_09_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_23 :
    b6r4b_09_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_24 :
    b6r4b_09_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_25 :
    b6r4b_09_odBoxOk 9
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_26 :
    b6r4b_09_odBoxOk 9
      ⟨185, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_27 :
    b6r4b_09_odBoxOk 9
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_28 :
    b6r4b_09_odBoxOk 9
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_29 :
    b6r4b_09_odBoxOk 9
      ⟨197, 201, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_30 :
    b6r4b_09_odBoxOk 9
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_31 :
    b6r4b_09_odBoxOk 9
      ⟨205, 209, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_32 :
    b6r4b_09_odBoxOk 9
      ⟨209, 213, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_33 :
    b6r4b_09_odBoxOk 9
      ⟨213, 221, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_34 :
    b6r4b_09_odBoxOk 9
      ⟨221, 229, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_35 :
    b6r4b_09_odBoxOk 9
      ⟨229, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_36 :
    b6r4b_09_odBoxOk 9
      ⟨237, 245, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_37 :
    b6r4b_09_odBoxOk 9
      ⟨245, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_38 :
    b6r4b_09_odBoxOk 9
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_39 :
    b6r4b_09_odBoxOk 9
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_40 :
    b6r4b_09_odBoxOk 9
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_41 :
    b6r4b_09_odBoxOk 9
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_42 :
    b6r4b_09_odBoxOk 9
      ⟨285, 293, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_43 :
    b6r4b_09_odBoxOk 9
      ⟨293, 301, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_44 :
    b6r4b_09_odBoxOk 9
      ⟨301, 309, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_45 :
    b6r4b_09_odBoxOk 9
      ⟨309, 325, 16, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_46 :
    b6r4b_09_odBoxOk 9
      ⟨325, 341, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_47 :
    b6r4b_09_odBoxOk 9
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_48 :
    b6r4b_09_odBoxOk 9
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_49 :
    b6r4b_09_odBoxOk 9
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_50 :
    b6r4b_09_odBoxOk 9
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_51 :
    b6r4b_09_odBoxOk 9
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_52 :
    b6r4b_09_odBoxOk 9
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_53 :
    b6r4b_09_odBoxOk 9
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_54 :
    b6r4b_09_odBoxOk 9
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_55 :
    b6r4b_09_odBoxOk 9
      ⟨469, 485, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_56 :
    b6r4b_09_odBoxOk 9
      ⟨485, 501, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_57 :
    b6r4b_09_odBoxOk 9
      ⟨501, 533, 16, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_58 :
    b6r4b_09_odBoxOk 9
      ⟨533, 565, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_59 :
    b6r4b_09_odBoxOk 9
      ⟨565, 597, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_60 :
    b6r4b_09_odBoxOk 9
      ⟨597, 629, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_61 :
    b6r4b_09_odBoxOk 9
      ⟨629, 661, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_62 :
    b6r4b_09_odBoxOk 9
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_63 :
    b6r4b_09_odBoxOk 9
      ⟨693, 725, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_09_od9_64 :
    b6r4b_09_odBoxOk 9
      ⟨725, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_09_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_09_pPos b6r4b_09_pNeg b6r4b_09_pPosCol b6r4b_09_pNegCol
      10361 10368 27988 27992 20000 9
      48 1 10 1 b6r4b_09_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_09_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
