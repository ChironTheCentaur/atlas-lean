/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.51805]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b3b_09bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbba_od4_0 :
    b3b_09bbbba_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_1 :
    b3b_09bbbba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_2 :
    b3b_09bbbba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_3 :
    b3b_09bbbba_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_4 :
    b3b_09bbbba_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_5 :
    b3b_09bbbba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_6 :
    b3b_09bbbba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_7 :
    b3b_09bbbba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_8 :
    b3b_09bbbba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_9 :
    b3b_09bbbba_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_10 :
    b3b_09bbbba_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_11 :
    b3b_09bbbba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_12 :
    b3b_09bbbba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_13 :
    b3b_09bbbba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_14 :
    b3b_09bbbba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_15 :
    b3b_09bbbba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_16 :
    b3b_09bbbba_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_17 :
    b3b_09bbbba_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_18 :
    b3b_09bbbba_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_19 :
    b3b_09bbbba_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_20 :
    b3b_09bbbba_odBoxOk 4
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_21 :
    b3b_09bbbba_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_22 :
    b3b_09bbbba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_23 :
    b3b_09bbbba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_24 :
    b3b_09bbbba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_25 :
    b3b_09bbbba_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_26 :
    b3b_09bbbba_odBoxOk 4
      ⟨391, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_27 :
    b3b_09bbbba_odBoxOk 4
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_28 :
    b3b_09bbbba_odBoxOk 4
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_29 :
    b3b_09bbbba_odBoxOk 4
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_30 :
    b3b_09bbbba_odBoxOk 4
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_31 :
    b3b_09bbbba_odBoxOk 4
      ⟨401, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_32 :
    b3b_09bbbba_odBoxOk 4
      ⟨405, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_33 :
    b3b_09bbbba_odBoxOk 4
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_34 :
    b3b_09bbbba_odBoxOk 4
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_35 :
    b3b_09bbbba_odBoxOk 4
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_36 :
    b3b_09bbbba_odBoxOk 4
      ⟨421, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_37 :
    b3b_09bbbba_odBoxOk 4
      ⟨425, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_38 :
    b3b_09bbbba_odBoxOk 4
      ⟨433, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_39 :
    b3b_09bbbba_odBoxOk 4
      ⟨441, 449, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_40 :
    b3b_09bbbba_odBoxOk 4
      ⟨449, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_41 :
    b3b_09bbbba_odBoxOk 4
      ⟨457, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_42 :
    b3b_09bbbba_odBoxOk 4
      ⟨465, 473, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_43 :
    b3b_09bbbba_odBoxOk 4
      ⟨473, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_44 :
    b3b_09bbbba_odBoxOk 4
      ⟨481, 489, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_45 :
    b3b_09bbbba_odBoxOk 4
      ⟨489, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_46 :
    b3b_09bbbba_odBoxOk 4
      ⟨497, 513, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_47 :
    b3b_09bbbba_odBoxOk 4
      ⟨513, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_48 :
    b3b_09bbbba_odBoxOk 4
      ⟨529, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_49 :
    b3b_09bbbba_odBoxOk 4
      ⟨545, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_50 :
    b3b_09bbbba_odBoxOk 4
      ⟨561, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_51 :
    b3b_09bbbba_odBoxOk 4
      ⟨577, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_52 :
    b3b_09bbbba_odBoxOk 4
      ⟨593, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_53 :
    b3b_09bbbba_odBoxOk 4
      ⟨609, 625, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_54 :
    b3b_09bbbba_odBoxOk 4
      ⟨625, 641, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_55 :
    b3b_09bbbba_odBoxOk 4
      ⟨641, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_56 :
    b3b_09bbbba_odBoxOk 4
      ⟨657, 673, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_57 :
    b3b_09bbbba_odBoxOk 4
      ⟨673, 689, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_58 :
    b3b_09bbbba_odBoxOk 4
      ⟨689, 705, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_59 :
    b3b_09bbbba_odBoxOk 4
      ⟨705, 721, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_60 :
    b3b_09bbbba_odBoxOk 4
      ⟨721, 753, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_61 :
    b3b_09bbbba_odBoxOk 4
      ⟨753, 785, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_62 :
    b3b_09bbbba_odBoxOk 4
      ⟨785, 817, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_63 :
    b3b_09bbbba_odBoxOk 4
      ⟨817, 849, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_64 :
    b3b_09bbbba_odBoxOk 4
      ⟨849, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_65 :
    b3b_09bbbba_odBoxOk 4
      ⟨881, 913, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_66 :
    b3b_09bbbba_odBoxOk 4
      ⟨913, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_67 :
    b3b_09bbbba_odBoxOk 4
      ⟨945, 977, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_68 :
    b3b_09bbbba_odBoxOk 4
      ⟨977, 1009, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_69 :
    b3b_09bbbba_odBoxOk 4
      ⟨1009, 1041, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_70 :
    b3b_09bbbba_odBoxOk 4
      ⟨1041, 1105, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_71 :
    b3b_09bbbba_odBoxOk 4
      ⟨1105, 1169, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_72 :
    b3b_09bbbba_odBoxOk 4
      ⟨1169, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_73 :
    b3b_09bbbba_odBoxOk 4
      ⟨1233, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_74 :
    b3b_09bbbba_odBoxOk 4
      ⟨1297, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_75 :
    b3b_09bbbba_odBoxOk 4
      ⟨1361, 1425, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_76 :
    b3b_09bbbba_odBoxOk 4
      ⟨1425, 1489, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_77 :
    b3b_09bbbba_odBoxOk 4
      ⟨1489, 1553, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_78 :
    b3b_09bbbba_odBoxOk 4
      ⟨1553, 1681, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_79 :
    b3b_09bbbba_odBoxOk 4
      ⟨1681, 1809, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_80 :
    b3b_09bbbba_odBoxOk 4
      ⟨1809, 1937, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_81 :
    b3b_09bbbba_odBoxOk 4
      ⟨1937, 2065, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_82 :
    b3b_09bbbba_odBoxOk 4
      ⟨2065, 2193, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_83 :
    b3b_09bbbba_odBoxOk 4
      ⟨2193, 2321, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_84 :
    b3b_09bbbba_odBoxOk 4
      ⟨2321, 2449, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_85 :
    b3b_09bbbba_odBoxOk 4
      ⟨2449, 2577, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_86 :
    b3b_09bbbba_odBoxOk 4
      ⟨2577, 2833, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_87 :
    b3b_09bbbba_odBoxOk 4
      ⟨2833, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 4
      48 1
      721 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 4
      48 1
      5 1 (b3b_09bbbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_59 <|
  hr
private theorem b3b_09bbbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 4
      48 1
      721 64 b3b_09bbbba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbba_od4_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbba_pPos b3b_09bbbba_pNeg b3b_09bbbba_pPosCol b3b_09bbbba_pNegCol
      10354 10361 26385 26400 20000 4
      48 1
      5 1 b3b_09bbbba_od4_boxes = true :=
  b3b_09bbbba_od4_ok_s0 <|
  b3b_09bbbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
