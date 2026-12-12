/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.27875,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8a_31bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31bbb_od6_0 :
    m8a_31bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_1 :
    m8a_31bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_2 :
    m8a_31bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_3 :
    m8a_31bbb_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_4 :
    m8a_31bbb_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_5 :
    m8a_31bbb_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_6 :
    m8a_31bbb_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_7 :
    m8a_31bbb_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_8 :
    m8a_31bbb_odBoxOk 6
      ⟨235, 236, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_9 :
    m8a_31bbb_odBoxOk 6
      ⟨472, 473, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_10 :
    m8a_31bbb_odBoxOk 6
      ⟨473, 474, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_11 :
    m8a_31bbb_odBoxOk 6
      ⟨474, 475, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_12 :
    m8a_31bbb_odBoxOk 6
      ⟨475, 476, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_13 :
    m8a_31bbb_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_14 :
    m8a_31bbb_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_15 :
    m8a_31bbb_odBoxOk 6
      ⟨239, 240, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_16 :
    m8a_31bbb_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_17 :
    m8a_31bbb_odBoxOk 6
      ⟨481, 483, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_18 :
    m8a_31bbb_odBoxOk 6
      ⟨483, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_19 :
    m8a_31bbb_odBoxOk 6
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_20 :
    m8a_31bbb_odBoxOk 6
      ⟨487, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_21 :
    m8a_31bbb_odBoxOk 6
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_22 :
    m8a_31bbb_odBoxOk 6
      ⟨491, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_23 :
    m8a_31bbb_odBoxOk 6
      ⟨493, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_24 :
    m8a_31bbb_odBoxOk 6
      ⟨497, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_25 :
    m8a_31bbb_odBoxOk 6
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_26 :
    m8a_31bbb_odBoxOk 6
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_27 :
    m8a_31bbb_odBoxOk 6
      ⟨509, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_28 :
    m8a_31bbb_odBoxOk 6
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_29 :
    m8a_31bbb_odBoxOk 6
      ⟨517, 525, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_30 :
    m8a_31bbb_odBoxOk 6
      ⟨525, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_31 :
    m8a_31bbb_odBoxOk 6
      ⟨533, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_32 :
    m8a_31bbb_odBoxOk 6
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_33 :
    m8a_31bbb_odBoxOk 6
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_34 :
    m8a_31bbb_odBoxOk 6
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_35 :
    m8a_31bbb_odBoxOk 6
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_36 :
    m8a_31bbb_odBoxOk 6
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_37 :
    m8a_31bbb_odBoxOk 6
      ⟨581, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_38 :
    m8a_31bbb_odBoxOk 6
      ⟨597, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_39 :
    m8a_31bbb_odBoxOk 6
      ⟨613, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_40 :
    m8a_31bbb_odBoxOk 6
      ⟨629, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_41 :
    m8a_31bbb_odBoxOk 6
      ⟨645, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_42 :
    m8a_31bbb_odBoxOk 6
      ⟨661, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_43 :
    m8a_31bbb_odBoxOk 6
      ⟨677, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_44 :
    m8a_31bbb_odBoxOk 6
      ⟨693, 709, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_45 :
    m8a_31bbb_odBoxOk 6
      ⟨709, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_46 :
    m8a_31bbb_odBoxOk 6
      ⟨741, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_47 :
    m8a_31bbb_odBoxOk 6
      ⟨773, 805, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_48 :
    m8a_31bbb_odBoxOk 6
      ⟨805, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_49 :
    m8a_31bbb_odBoxOk 6
      ⟨837, 869, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_50 :
    m8a_31bbb_odBoxOk 6
      ⟨869, 901, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_51 :
    m8a_31bbb_odBoxOk 6
      ⟨901, 933, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_52 :
    m8a_31bbb_odBoxOk 6
      ⟨933, 997, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_53 :
    m8a_31bbb_odBoxOk 6
      ⟨997, 1061, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_54 :
    m8a_31bbb_odBoxOk 6
      ⟨1061, 1125, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_55 :
    m8a_31bbb_odBoxOk 6
      ⟨1125, 1189, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_56 :
    m8a_31bbb_odBoxOk 6
      ⟨1189, 1253, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_57 :
    m8a_31bbb_odBoxOk 6
      ⟨1253, 1317, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_58 :
    m8a_31bbb_odBoxOk 6
      ⟨1317, 1381, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_59 :
    m8a_31bbb_odBoxOk 6
      ⟨1381, 1509, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_60 :
    m8a_31bbb_odBoxOk 6
      ⟨1509, 1637, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_61 :
    m8a_31bbb_odBoxOk 6
      ⟨1637, 1765, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_62 :
    m8a_31bbb_odBoxOk 6
      ⟨1765, 1893, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_63 :
    m8a_31bbb_odBoxOk 6
      ⟨1893, 2021, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_64 :
    m8a_31bbb_odBoxOk 6
      ⟨2021, 2149, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_65 :
    m8a_31bbb_odBoxOk 6
      ⟨2149, 2277, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_66 :
    m8a_31bbb_odBoxOk 6
      ⟨2277, 2533, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_67 :
    m8a_31bbb_odBoxOk 6
      ⟨2533, 2789, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_68 :
    m8a_31bbb_odBoxOk 6
      ⟨2789, 3045, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bbb_od6_69 :
    m8a_31bbb_odBoxOk 6
      ⟨3045, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_31bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bbb_pPos m8a_31bbb_pNeg m8a_31bbb_pPosCol m8a_31bbb_pNegCol
      2066 2068 5115 5120 4000 6
      48 1 7 1 m8a_31bbb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bbb_od6_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
