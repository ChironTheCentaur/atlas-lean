/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS31Core

/-!
# Single Spin Chunk 3 for `[0.5075, 0.5085] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..10]` for `ltS31` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS31_sp8_0 :
    ltS31_boxOk 8 ⟨576, 577, 64, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_1 :
    ltS31_boxOk 8 ⟨577, 579, 64, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_2 :
    ltS31_boxOk 8 ⟨579, 581, 64, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_3 :
    ltS31_boxOk 8 ⟨581, 585, 64, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_4 :
    ltS31_boxOk 8 ⟨585, 589, 64, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_5 :
    ltS31_boxOk 8 ⟨589, 593, 64, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_6 :
    ltS31_boxOk 8 ⟨593, 597, 64, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_7 :
    ltS31_boxOk 8 ⟨597, 601, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_8 :
    ltS31_boxOk 8 ⟨601, 609, 64, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_9 :
    ltS31_boxOk 8 ⟨609, 617, 64, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_10 :
    ltS31_boxOk 8 ⟨617, 625, 64, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_11 :
    ltS31_boxOk 8 ⟨625, 633, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_12 :
    ltS31_boxOk 8 ⟨633, 641, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_13 :
    ltS31_boxOk 8 ⟨641, 649, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_14 :
    ltS31_boxOk 8 ⟨649, 657, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_15 :
    ltS31_boxOk 8 ⟨657, 665, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_16 :
    ltS31_boxOk 8 ⟨665, 673, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_17 :
    ltS31_boxOk 8 ⟨673, 681, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_18 :
    ltS31_boxOk 8 ⟨681, 689, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_19 :
    ltS31_boxOk 8 ⟨689, 697, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_20 :
    ltS31_boxOk 8 ⟨697, 705, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_21 :
    ltS31_boxOk 8 ⟨705, 713, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_22 :
    ltS31_boxOk 8 ⟨713, 721, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_23 :
    ltS31_boxOk 8 ⟨721, 737, 64, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_24 :
    ltS31_boxOk 8 ⟨737, 753, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_25 :
    ltS31_boxOk 8 ⟨753, 769, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_26 :
    ltS31_boxOk 8 ⟨769, 785, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_27 :
    ltS31_boxOk 8 ⟨785, 801, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_28 :
    ltS31_boxOk 8 ⟨801, 817, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_29 :
    ltS31_boxOk 8 ⟨817, 833, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_30 :
    ltS31_boxOk 8 ⟨833, 849, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_31 :
    ltS31_boxOk 8 ⟨849, 865, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_32 :
    ltS31_boxOk 8 ⟨865, 881, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_33 :
    ltS31_boxOk 8 ⟨881, 897, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_34 :
    ltS31_boxOk 8 ⟨897, 913, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_35 :
    ltS31_boxOk 8 ⟨913, 929, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_36 :
    ltS31_boxOk 8 ⟨929, 945, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_37 :
    ltS31_boxOk 8 ⟨945, 961, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_38 :
    ltS31_boxOk 8 ⟨961, 977, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_39 :
    ltS31_boxOk 8 ⟨977, 1009, 64, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_40 :
    ltS31_boxOk 8 ⟨1009, 1041, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_41 :
    ltS31_boxOk 8 ⟨1041, 1073, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_42 :
    ltS31_boxOk 8 ⟨1073, 1105, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_43 :
    ltS31_boxOk 8 ⟨1105, 1137, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_44 :
    ltS31_boxOk 8 ⟨1137, 1169, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_45 :
    ltS31_boxOk 8 ⟨1169, 1201, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_46 :
    ltS31_boxOk 8 ⟨1201, 1233, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_47 :
    ltS31_boxOk 8 ⟨1233, 1265, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_48 :
    ltS31_boxOk 8 ⟨1265, 1297, 64, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_49 :
    ltS31_boxOk 8 ⟨1297, 1329, 64, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_50 :
    ltS31_boxOk 8 ⟨1329, 1393, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_51 :
    ltS31_boxOk 8 ⟨1393, 1457, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_52 :
    ltS31_boxOk 8 ⟨1457, 1521, 64, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_53 :
    ltS31_boxOk 8 ⟨1521, 1585, 64, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_54 :
    ltS31_boxOk 8 ⟨1585, 1649, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_55 :
    ltS31_boxOk 8 ⟨1649, 1713, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_56 :
    ltS31_boxOk 8 ⟨1713, 1777, 64, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_57 :
    ltS31_boxOk 8 ⟨1777, 1841, 64, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_58 :
    ltS31_boxOk 8 ⟨1841, 1905, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_59 :
    ltS31_boxOk 8 ⟨1905, 1969, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_60 :
    ltS31_boxOk 8 ⟨1969, 2033, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_61 :
    ltS31_boxOk 8 ⟨2033, 2097, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_62 :
    ltS31_boxOk 8 ⟨2097, 2225, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_63 :
    ltS31_boxOk 8 ⟨2225, 2353, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_64 :
    ltS31_boxOk 8 ⟨2353, 2481, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_65 :
    ltS31_boxOk 8 ⟨2481, 2609, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_66 :
    ltS31_boxOk 8 ⟨2609, 2737, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_67 :
    ltS31_boxOk 8 ⟨2737, 2865, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_68 :
    ltS31_boxOk 8 ⟨2865, 2993, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_69 :
    ltS31_boxOk 8 ⟨2993, 3121, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_70 :
    ltS31_boxOk 8 ⟨3121, 3249, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_71 :
    ltS31_boxOk 8 ⟨3249, 3377, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_72 :
    ltS31_boxOk 8 ⟨3377, 3505, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_73 :
    ltS31_boxOk 8 ⟨3505, 3633, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_74 :
    ltS31_boxOk 8 ⟨3633, 3889, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_75 :
    ltS31_boxOk 8 ⟨3889, 4145, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_76 :
    ltS31_boxOk 8 ⟨8290, 8753, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp8_77 :
    ltS31_boxOk 8 ⟨8753, 9216, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      8 72 1 9 1 ltS31_sp8_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp8_77 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS31_sp10_0 :
    ltS31_boxOk 10 ⟨704, 705, 64, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_1 :
    ltS31_boxOk 10 ⟨705, 707, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_2 :
    ltS31_boxOk 10 ⟨707, 711, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_3 :
    ltS31_boxOk 10 ⟨711, 715, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_4 :
    ltS31_boxOk 10 ⟨715, 723, 64, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_5 :
    ltS31_boxOk 10 ⟨723, 731, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_6 :
    ltS31_boxOk 10 ⟨731, 739, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_7 :
    ltS31_boxOk 10 ⟨739, 747, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_8 :
    ltS31_boxOk 10 ⟨747, 755, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_9 :
    ltS31_boxOk 10 ⟨755, 763, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_10 :
    ltS31_boxOk 10 ⟨763, 771, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_11 :
    ltS31_boxOk 10 ⟨771, 779, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_12 :
    ltS31_boxOk 10 ⟨779, 787, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_13 :
    ltS31_boxOk 10 ⟨787, 803, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_14 :
    ltS31_boxOk 10 ⟨803, 819, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_15 :
    ltS31_boxOk 10 ⟨819, 835, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_16 :
    ltS31_boxOk 10 ⟨835, 851, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_17 :
    ltS31_boxOk 10 ⟨851, 867, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_18 :
    ltS31_boxOk 10 ⟨867, 883, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_19 :
    ltS31_boxOk 10 ⟨883, 899, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_20 :
    ltS31_boxOk 10 ⟨899, 915, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_21 :
    ltS31_boxOk 10 ⟨915, 931, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_22 :
    ltS31_boxOk 10 ⟨931, 947, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_23 :
    ltS31_boxOk 10 ⟨947, 963, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_24 :
    ltS31_boxOk 10 ⟨963, 979, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_25 :
    ltS31_boxOk 10 ⟨979, 995, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_26 :
    ltS31_boxOk 10 ⟨995, 1011, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_27 :
    ltS31_boxOk 10 ⟨1011, 1027, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_28 :
    ltS31_boxOk 10 ⟨1027, 1043, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_29 :
    ltS31_boxOk 10 ⟨1043, 1059, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_30 :
    ltS31_boxOk 10 ⟨1059, 1075, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_31 :
    ltS31_boxOk 10 ⟨1075, 1091, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_32 :
    ltS31_boxOk 10 ⟨1091, 1123, 64, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_33 :
    ltS31_boxOk 10 ⟨1123, 1155, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_34 :
    ltS31_boxOk 10 ⟨1155, 1187, 64, 27, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_35 :
    ltS31_boxOk 10 ⟨1187, 1219, 64, 27, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_36 :
    ltS31_boxOk 10 ⟨1219, 1251, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_37 :
    ltS31_boxOk 10 ⟨1251, 1283, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_38 :
    ltS31_boxOk 10 ⟨1283, 1315, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_39 :
    ltS31_boxOk 10 ⟨1315, 1347, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_40 :
    ltS31_boxOk 10 ⟨1347, 1379, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_41 :
    ltS31_boxOk 10 ⟨1379, 1411, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_42 :
    ltS31_boxOk 10 ⟨1411, 1443, 64, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_43 :
    ltS31_boxOk 10 ⟨1443, 1507, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_44 :
    ltS31_boxOk 10 ⟨1507, 1571, 64, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_45 :
    ltS31_boxOk 10 ⟨1571, 1635, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_46 :
    ltS31_boxOk 10 ⟨1635, 1699, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_47 :
    ltS31_boxOk 10 ⟨1699, 1763, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_48 :
    ltS31_boxOk 10 ⟨1763, 1827, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_49 :
    ltS31_boxOk 10 ⟨1827, 1891, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_50 :
    ltS31_boxOk 10 ⟨1891, 1955, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_51 :
    ltS31_boxOk 10 ⟨1955, 2019, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_52 :
    ltS31_boxOk 10 ⟨2019, 2083, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_53 :
    ltS31_boxOk 10 ⟨2083, 2147, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_54 :
    ltS31_boxOk 10 ⟨2147, 2211, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_55 :
    ltS31_boxOk 10 ⟨2211, 2339, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_56 :
    ltS31_boxOk 10 ⟨2339, 2467, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_57 :
    ltS31_boxOk 10 ⟨2467, 2595, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_58 :
    ltS31_boxOk 10 ⟨2595, 2723, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_59 :
    ltS31_boxOk 10 ⟨2723, 2851, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_60 :
    ltS31_boxOk 10 ⟨2851, 2979, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_61 :
    ltS31_boxOk 10 ⟨2979, 3107, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_62 :
    ltS31_boxOk 10 ⟨3107, 3235, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_63 :
    ltS31_boxOk 10 ⟨3235, 3363, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_64 :
    ltS31_boxOk 10 ⟨3363, 3491, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_65 :
    ltS31_boxOk 10 ⟨3491, 3619, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_66 :
    ltS31_boxOk 10 ⟨3619, 3747, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_67 :
    ltS31_boxOk 10 ⟨3747, 4003, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_68 :
    ltS31_boxOk 10 ⟨4003, 4259, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_69 :
    ltS31_boxOk 10 ⟨8518, 8867, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp10_70 :
    ltS31_boxOk 10 ⟨8867, 9216, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS31_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      10 72 1 11 1 ltS31_sp10_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp10_70 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
