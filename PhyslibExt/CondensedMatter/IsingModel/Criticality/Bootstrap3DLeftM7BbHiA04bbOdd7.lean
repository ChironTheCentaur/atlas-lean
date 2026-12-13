/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA04bbCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.363125,1.365]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbha_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_04bb_od7_0 :
    m7bbha_04bb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_1 :
    m7bbha_04bb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_2 :
    m7bbha_04bb_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_3 :
    m7bbha_04bb_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_4 :
    m7bbha_04bb_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_5 :
    m7bbha_04bb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_6 :
    m7bbha_04bb_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_7 :
    m7bbha_04bb_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_8 :
    m7bbha_04bb_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_9 :
    m7bbha_04bb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_10 :
    m7bbha_04bb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_11 :
    m7bbha_04bb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_12 :
    m7bbha_04bb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_13 :
    m7bbha_04bb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_14 :
    m7bbha_04bb_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_15 :
    m7bbha_04bb_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_16 :
    m7bbha_04bb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_17 :
    m7bbha_04bb_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_18 :
    m7bbha_04bb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_19 :
    m7bbha_04bb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_20 :
    m7bbha_04bb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_21 :
    m7bbha_04bb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_22 :
    m7bbha_04bb_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_23 :
    m7bbha_04bb_odBoxOk 7
      ⟨569, 571, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_24 :
    m7bbha_04bb_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_25 :
    m7bbha_04bb_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_26 :
    m7bbha_04bb_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_27 :
    m7bbha_04bb_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_28 :
    m7bbha_04bb_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_29 :
    m7bbha_04bb_odBoxOk 7
      ⟨581, 585, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_30 :
    m7bbha_04bb_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_31 :
    m7bbha_04bb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_32 :
    m7bbha_04bb_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_33 :
    m7bbha_04bb_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_34 :
    m7bbha_04bb_odBoxOk 7
      ⟨601, 609, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_35 :
    m7bbha_04bb_odBoxOk 7
      ⟨609, 617, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_36 :
    m7bbha_04bb_odBoxOk 7
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_37 :
    m7bbha_04bb_odBoxOk 7
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_38 :
    m7bbha_04bb_odBoxOk 7
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_39 :
    m7bbha_04bb_odBoxOk 7
      ⟨641, 649, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_40 :
    m7bbha_04bb_odBoxOk 7
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_41 :
    m7bbha_04bb_odBoxOk 7
      ⟨657, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_42 :
    m7bbha_04bb_odBoxOk 7
      ⟨673, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_43 :
    m7bbha_04bb_odBoxOk 7
      ⟨689, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_44 :
    m7bbha_04bb_odBoxOk 7
      ⟨705, 721, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_45 :
    m7bbha_04bb_odBoxOk 7
      ⟨721, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_46 :
    m7bbha_04bb_odBoxOk 7
      ⟨737, 753, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_47 :
    m7bbha_04bb_odBoxOk 7
      ⟨753, 769, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_48 :
    m7bbha_04bb_odBoxOk 7
      ⟨769, 785, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_49 :
    m7bbha_04bb_odBoxOk 7
      ⟨785, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_50 :
    m7bbha_04bb_odBoxOk 7
      ⟨817, 849, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_51 :
    m7bbha_04bb_odBoxOk 7
      ⟨849, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_52 :
    m7bbha_04bb_odBoxOk 7
      ⟨881, 913, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_53 :
    m7bbha_04bb_odBoxOk 7
      ⟨913, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_54 :
    m7bbha_04bb_odBoxOk 7
      ⟨945, 977, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_55 :
    m7bbha_04bb_odBoxOk 7
      ⟨977, 1009, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_56 :
    m7bbha_04bb_odBoxOk 7
      ⟨1009, 1041, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_57 :
    m7bbha_04bb_odBoxOk 7
      ⟨1041, 1073, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_58 :
    m7bbha_04bb_odBoxOk 7
      ⟨1073, 1105, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_59 :
    m7bbha_04bb_odBoxOk 7
      ⟨1105, 1169, 64, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_60 :
    m7bbha_04bb_odBoxOk 7
      ⟨1169, 1233, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_61 :
    m7bbha_04bb_odBoxOk 7
      ⟨1233, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_62 :
    m7bbha_04bb_odBoxOk 7
      ⟨1297, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_63 :
    m7bbha_04bb_odBoxOk 7
      ⟨1361, 1425, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_64 :
    m7bbha_04bb_odBoxOk 7
      ⟨1425, 1489, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_65 :
    m7bbha_04bb_odBoxOk 7
      ⟨1489, 1553, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_66 :
    m7bbha_04bb_odBoxOk 7
      ⟨1553, 1617, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_67 :
    m7bbha_04bb_odBoxOk 7
      ⟨1617, 1681, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_68 :
    m7bbha_04bb_odBoxOk 7
      ⟨1681, 1745, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_69 :
    m7bbha_04bb_odBoxOk 7
      ⟨1745, 1809, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_70 :
    m7bbha_04bb_odBoxOk 7
      ⟨1809, 1937, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_71 :
    m7bbha_04bb_odBoxOk 7
      ⟨1937, 2065, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_72 :
    m7bbha_04bb_odBoxOk 7
      ⟨2065, 2193, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_73 :
    m7bbha_04bb_odBoxOk 7
      ⟨2193, 2321, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_74 :
    m7bbha_04bb_odBoxOk 7
      ⟨2321, 2449, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_75 :
    m7bbha_04bb_odBoxOk 7
      ⟨2449, 2577, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_76 :
    m7bbha_04bb_odBoxOk 7
      ⟨2577, 2705, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_77 :
    m7bbha_04bb_odBoxOk 7
      ⟨2705, 2833, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_78 :
    m7bbha_04bb_odBoxOk 7
      ⟨5666, 5905, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od7_79 :
    m7bbha_04bb_odBoxOk 7
      ⟨5905, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbha_04bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 7
      48 1 8 1 m7bbha_04bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od7_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
