/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01aabbCore

/-!
# Mixed Odd Chunk 7 for `[0.517744,0.517787]x[1.3997,1.3998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r5b_01aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5b_01aabb_od7_0 :
    b6r5b_01aabb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_1 :
    b6r5b_01aabb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_2 :
    b6r5b_01aabb_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_3 :
    b6r5b_01aabb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_4 :
    b6r5b_01aabb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_5 :
    b6r5b_01aabb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_6 :
    b6r5b_01aabb_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_7 :
    b6r5b_01aabb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_8 :
    b6r5b_01aabb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_9 :
    b6r5b_01aabb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_10 :
    b6r5b_01aabb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_11 :
    b6r5b_01aabb_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_12 :
    b6r5b_01aabb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_13 :
    b6r5b_01aabb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_14 :
    b6r5b_01aabb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_15 :
    b6r5b_01aabb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_16 :
    b6r5b_01aabb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_17 :
    b6r5b_01aabb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_18 :
    b6r5b_01aabb_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_19 :
    b6r5b_01aabb_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_20 :
    b6r5b_01aabb_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_21 :
    b6r5b_01aabb_odBoxOk 7
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_22 :
    b6r5b_01aabb_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_23 :
    b6r5b_01aabb_odBoxOk 7
      ⟨577, 581, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_24 :
    b6r5b_01aabb_odBoxOk 7
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_25 :
    b6r5b_01aabb_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_26 :
    b6r5b_01aabb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_27 :
    b6r5b_01aabb_odBoxOk 7
      ⟨593, 601, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_28 :
    b6r5b_01aabb_odBoxOk 7
      ⟨601, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_29 :
    b6r5b_01aabb_odBoxOk 7
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_30 :
    b6r5b_01aabb_odBoxOk 7
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_31 :
    b6r5b_01aabb_odBoxOk 7
      ⟨625, 633, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_32 :
    b6r5b_01aabb_odBoxOk 7
      ⟨633, 641, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_33 :
    b6r5b_01aabb_odBoxOk 7
      ⟨641, 649, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_34 :
    b6r5b_01aabb_odBoxOk 7
      ⟨649, 665, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_35 :
    b6r5b_01aabb_odBoxOk 7
      ⟨665, 681, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_36 :
    b6r5b_01aabb_odBoxOk 7
      ⟨681, 697, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_37 :
    b6r5b_01aabb_odBoxOk 7
      ⟨697, 713, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_38 :
    b6r5b_01aabb_odBoxOk 7
      ⟨713, 729, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_39 :
    b6r5b_01aabb_odBoxOk 7
      ⟨729, 745, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_40 :
    b6r5b_01aabb_odBoxOk 7
      ⟨745, 761, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_41 :
    b6r5b_01aabb_odBoxOk 7
      ⟨761, 777, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_42 :
    b6r5b_01aabb_odBoxOk 7
      ⟨777, 793, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_43 :
    b6r5b_01aabb_odBoxOk 7
      ⟨793, 825, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_44 :
    b6r5b_01aabb_odBoxOk 7
      ⟨825, 857, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_45 :
    b6r5b_01aabb_odBoxOk 7
      ⟨857, 889, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_46 :
    b6r5b_01aabb_odBoxOk 7
      ⟨889, 921, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_47 :
    b6r5b_01aabb_odBoxOk 7
      ⟨921, 953, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_48 :
    b6r5b_01aabb_odBoxOk 7
      ⟨953, 985, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_49 :
    b6r5b_01aabb_odBoxOk 7
      ⟨985, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_50 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1017, 1049, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_51 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1049, 1081, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_52 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1081, 1113, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_53 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1113, 1145, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_54 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1145, 1177, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_55 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1177, 1209, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_56 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1209, 1241, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_57 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1241, 1273, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_58 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1273, 1337, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_59 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1337, 1401, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_60 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1401, 1465, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_61 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1465, 1529, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_62 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1529, 1593, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_63 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1593, 1657, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_64 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1657, 1721, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_65 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1721, 1785, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_66 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1785, 1849, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_67 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1849, 1913, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_68 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1913, 1977, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_69 :
    b6r5b_01aabb_odBoxOk 7
      ⟨1977, 2041, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_70 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2041, 2169, 64, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_71 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2169, 2297, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_72 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2297, 2425, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_73 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2425, 2553, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_74 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2553, 2681, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_75 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2681, 2809, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_76 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2809, 2937, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od7_77 :
    b6r5b_01aabb_odBoxOk 7
      ⟨2937, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r5b_01aabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aabb_pPos b6r5b_01aabb_pNeg b6r5b_01aabb_pPosCol b6r5b_01aabb_pNegCol
      82839 82846 223952 223968 160000 7
      48 1 8 1 b6r5b_01aabb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od7_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
