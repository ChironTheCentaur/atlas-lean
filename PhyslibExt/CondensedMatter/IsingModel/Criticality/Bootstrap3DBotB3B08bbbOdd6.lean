/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.5177,0.5184]x[1.3125,1.314]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b3b_08bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_08bbb_od6_0 :
    b3b_08bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_1 :
    b3b_08bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_2 :
    b3b_08bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_3 :
    b3b_08bbb_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_4 :
    b3b_08bbb_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_5 :
    b3b_08bbb_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_6 :
    b3b_08bbb_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_7 :
    b3b_08bbb_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_8 :
    b3b_08bbb_odBoxOk 6
      ⟨235, 236, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_9 :
    b3b_08bbb_odBoxOk 6
      ⟨236, 237, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_10 :
    b3b_08bbb_odBoxOk 6
      ⟨474, 475, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_11 :
    b3b_08bbb_odBoxOk 6
      ⟨475, 476, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_12 :
    b3b_08bbb_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_13 :
    b3b_08bbb_odBoxOk 6
      ⟨477, 479, 64, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_14 :
    b3b_08bbb_odBoxOk 6
      ⟨479, 481, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_15 :
    b3b_08bbb_odBoxOk 6
      ⟨481, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_16 :
    b3b_08bbb_odBoxOk 6
      ⟨483, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_17 :
    b3b_08bbb_odBoxOk 6
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_18 :
    b3b_08bbb_odBoxOk 6
      ⟨487, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_19 :
    b3b_08bbb_odBoxOk 6
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_20 :
    b3b_08bbb_odBoxOk 6
      ⟨491, 495, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_21 :
    b3b_08bbb_odBoxOk 6
      ⟨495, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_22 :
    b3b_08bbb_odBoxOk 6
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_23 :
    b3b_08bbb_odBoxOk 6
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_24 :
    b3b_08bbb_odBoxOk 6
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_25 :
    b3b_08bbb_odBoxOk 6
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_26 :
    b3b_08bbb_odBoxOk 6
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_27 :
    b3b_08bbb_odBoxOk 6
      ⟨519, 527, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_28 :
    b3b_08bbb_odBoxOk 6
      ⟨527, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_29 :
    b3b_08bbb_odBoxOk 6
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_30 :
    b3b_08bbb_odBoxOk 6
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_31 :
    b3b_08bbb_odBoxOk 6
      ⟨551, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_32 :
    b3b_08bbb_odBoxOk 6
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_33 :
    b3b_08bbb_odBoxOk 6
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_34 :
    b3b_08bbb_odBoxOk 6
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_35 :
    b3b_08bbb_odBoxOk 6
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_36 :
    b3b_08bbb_odBoxOk 6
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_37 :
    b3b_08bbb_odBoxOk 6
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_38 :
    b3b_08bbb_odBoxOk 6
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_39 :
    b3b_08bbb_odBoxOk 6
      ⟨615, 631, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_40 :
    b3b_08bbb_odBoxOk 6
      ⟨631, 647, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_41 :
    b3b_08bbb_odBoxOk 6
      ⟨647, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_42 :
    b3b_08bbb_odBoxOk 6
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_43 :
    b3b_08bbb_odBoxOk 6
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_44 :
    b3b_08bbb_odBoxOk 6
      ⟨695, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_45 :
    b3b_08bbb_odBoxOk 6
      ⟨711, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_46 :
    b3b_08bbb_odBoxOk 6
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_47 :
    b3b_08bbb_odBoxOk 6
      ⟨743, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_48 :
    b3b_08bbb_odBoxOk 6
      ⟨759, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_49 :
    b3b_08bbb_odBoxOk 6
      ⟨775, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_50 :
    b3b_08bbb_odBoxOk 6
      ⟨791, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_51 :
    b3b_08bbb_odBoxOk 6
      ⟨807, 823, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_52 :
    b3b_08bbb_odBoxOk 6
      ⟨823, 855, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_53 :
    b3b_08bbb_odBoxOk 6
      ⟨855, 887, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_54 :
    b3b_08bbb_odBoxOk 6
      ⟨887, 919, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_55 :
    b3b_08bbb_odBoxOk 6
      ⟨919, 951, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_56 :
    b3b_08bbb_odBoxOk 6
      ⟨951, 983, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_57 :
    b3b_08bbb_odBoxOk 6
      ⟨983, 1015, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_58 :
    b3b_08bbb_odBoxOk 6
      ⟨1015, 1047, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_59 :
    b3b_08bbb_odBoxOk 6
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_60 :
    b3b_08bbb_odBoxOk 6
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_61 :
    b3b_08bbb_odBoxOk 6
      ⟨1111, 1175, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_62 :
    b3b_08bbb_odBoxOk 6
      ⟨1175, 1239, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_63 :
    b3b_08bbb_odBoxOk 6
      ⟨1239, 1303, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_64 :
    b3b_08bbb_odBoxOk 6
      ⟨1303, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_65 :
    b3b_08bbb_odBoxOk 6
      ⟨1367, 1431, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_66 :
    b3b_08bbb_odBoxOk 6
      ⟨1431, 1495, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_67 :
    b3b_08bbb_odBoxOk 6
      ⟨1495, 1559, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_68 :
    b3b_08bbb_odBoxOk 6
      ⟨1559, 1687, 64, 24, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_69 :
    b3b_08bbb_odBoxOk 6
      ⟨1687, 1815, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_70 :
    b3b_08bbb_odBoxOk 6
      ⟨1815, 1943, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_71 :
    b3b_08bbb_odBoxOk 6
      ⟨1943, 2071, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_72 :
    b3b_08bbb_odBoxOk 6
      ⟨2071, 2199, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_73 :
    b3b_08bbb_odBoxOk 6
      ⟨2199, 2327, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_74 :
    b3b_08bbb_odBoxOk 6
      ⟨2327, 2455, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_75 :
    b3b_08bbb_odBoxOk 6
      ⟨2455, 2583, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_76 :
    b3b_08bbb_odBoxOk 6
      ⟨2583, 2839, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08bbb_od6_77 :
    b3b_08bbb_odBoxOk 6
      ⟨2839, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_08bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08bbb_pPos b3b_08bbb_pNeg b3b_08bbb_pPosCol b3b_08bbb_pNegCol
      5177 5184 13125 13140 10000 6
      48 1 7 1 b3b_08bbb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08bbb_od6_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
