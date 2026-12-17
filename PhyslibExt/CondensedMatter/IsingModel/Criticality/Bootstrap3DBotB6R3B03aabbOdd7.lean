/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03aabbCore

/-!
# Mixed Odd Chunk 7 for `[0.517744,0.517787]x[1.398875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r3b_03aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_03aabb_od7_0 :
    b6r3b_03aabb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_1 :
    b6r3b_03aabb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_2 :
    b6r3b_03aabb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_3 :
    b6r3b_03aabb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_4 :
    b6r3b_03aabb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_5 :
    b6r3b_03aabb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_6 :
    b6r3b_03aabb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_7 :
    b6r3b_03aabb_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_8 :
    b6r3b_03aabb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_9 :
    b6r3b_03aabb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_10 :
    b6r3b_03aabb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_11 :
    b6r3b_03aabb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_12 :
    b6r3b_03aabb_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_13 :
    b6r3b_03aabb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_14 :
    b6r3b_03aabb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_15 :
    b6r3b_03aabb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_16 :
    b6r3b_03aabb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_17 :
    b6r3b_03aabb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_18 :
    b6r3b_03aabb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_19 :
    b6r3b_03aabb_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_20 :
    b6r3b_03aabb_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_21 :
    b6r3b_03aabb_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_22 :
    b6r3b_03aabb_odBoxOk 7
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_23 :
    b6r3b_03aabb_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_24 :
    b6r3b_03aabb_odBoxOk 7
      ⟨577, 581, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_25 :
    b6r3b_03aabb_odBoxOk 7
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_26 :
    b6r3b_03aabb_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_27 :
    b6r3b_03aabb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_28 :
    b6r3b_03aabb_odBoxOk 7
      ⟨593, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_29 :
    b6r3b_03aabb_odBoxOk 7
      ⟨597, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_30 :
    b6r3b_03aabb_odBoxOk 7
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_31 :
    b6r3b_03aabb_odBoxOk 7
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_32 :
    b6r3b_03aabb_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_33 :
    b6r3b_03aabb_odBoxOk 7
      ⟨629, 637, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_34 :
    b6r3b_03aabb_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_35 :
    b6r3b_03aabb_odBoxOk 7
      ⟨645, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_36 :
    b6r3b_03aabb_odBoxOk 7
      ⟨661, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_37 :
    b6r3b_03aabb_odBoxOk 7
      ⟨677, 693, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_38 :
    b6r3b_03aabb_odBoxOk 7
      ⟨693, 709, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_39 :
    b6r3b_03aabb_odBoxOk 7
      ⟨709, 725, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_40 :
    b6r3b_03aabb_odBoxOk 7
      ⟨725, 741, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_41 :
    b6r3b_03aabb_odBoxOk 7
      ⟨741, 757, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_42 :
    b6r3b_03aabb_odBoxOk 7
      ⟨757, 773, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_43 :
    b6r3b_03aabb_odBoxOk 7
      ⟨773, 789, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_44 :
    b6r3b_03aabb_odBoxOk 7
      ⟨789, 805, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_45 :
    b6r3b_03aabb_odBoxOk 7
      ⟨805, 837, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_46 :
    b6r3b_03aabb_odBoxOk 7
      ⟨837, 869, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_47 :
    b6r3b_03aabb_odBoxOk 7
      ⟨869, 901, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_48 :
    b6r3b_03aabb_odBoxOk 7
      ⟨901, 933, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_49 :
    b6r3b_03aabb_odBoxOk 7
      ⟨933, 965, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_50 :
    b6r3b_03aabb_odBoxOk 7
      ⟨965, 997, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_51 :
    b6r3b_03aabb_odBoxOk 7
      ⟨997, 1029, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_52 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1029, 1061, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_53 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1061, 1093, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_54 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1093, 1125, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_55 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1125, 1157, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_56 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1157, 1189, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_57 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1189, 1221, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_58 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1221, 1253, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_59 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1253, 1285, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_60 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1285, 1349, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_61 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1349, 1413, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_62 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1413, 1477, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_63 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1477, 1541, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_64 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1541, 1605, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_65 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1605, 1669, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_66 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1669, 1733, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_67 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1733, 1797, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_68 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1797, 1861, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_69 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1861, 1925, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_70 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1925, 1989, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_71 :
    b6r3b_03aabb_odBoxOk 7
      ⟨1989, 2053, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_72 :
    b6r3b_03aabb_odBoxOk 7
      ⟨2053, 2181, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_73 :
    b6r3b_03aabb_odBoxOk 7
      ⟨2181, 2309, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_74 :
    b6r3b_03aabb_odBoxOk 7
      ⟨2309, 2437, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_75 :
    b6r3b_03aabb_odBoxOk 7
      ⟨2437, 2565, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_76 :
    b6r3b_03aabb_odBoxOk 7
      ⟨2565, 2693, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_77 :
    b6r3b_03aabb_odBoxOk 7
      ⟨2693, 2821, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_78 :
    b6r3b_03aabb_odBoxOk 7
      ⟨5642, 5893, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od7_79 :
    b6r3b_03aabb_odBoxOk 7
      ⟨5893, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r3b_03aabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 7
      48 1 8 1 b6r3b_03aabb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od7_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
