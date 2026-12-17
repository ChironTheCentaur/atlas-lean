/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A29bCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.517]x[1.2675,1.27]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8a_29b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_29b_od6_0 :
    m8a_29b_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_1 :
    m8a_29b_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_2 :
    m8a_29b_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_3 :
    m8a_29b_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_4 :
    m8a_29b_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_5 :
    m8a_29b_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_6 :
    m8a_29b_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_7 :
    m8a_29b_odBoxOk 6
      ⟨234, 235, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_8 :
    m8a_29b_odBoxOk 6
      ⟨235, 236, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_9 :
    m8a_29b_odBoxOk 6
      ⟨236, 237, 32, 41, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_10 :
    m8a_29b_odBoxOk 6
      ⟨474, 475, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_11 :
    m8a_29b_odBoxOk 6
      ⟨475, 477, 64, 41, 15, 5, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_12 :
    m8a_29b_odBoxOk 6
      ⟨477, 479, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_13 :
    m8a_29b_odBoxOk 6
      ⟨479, 481, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_14 :
    m8a_29b_odBoxOk 6
      ⟨481, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_15 :
    m8a_29b_odBoxOk 6
      ⟨483, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_16 :
    m8a_29b_odBoxOk 6
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_17 :
    m8a_29b_odBoxOk 6
      ⟨487, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_18 :
    m8a_29b_odBoxOk 6
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_19 :
    m8a_29b_odBoxOk 6
      ⟨491, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_20 :
    m8a_29b_odBoxOk 6
      ⟨495, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_21 :
    m8a_29b_odBoxOk 6
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_22 :
    m8a_29b_odBoxOk 6
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_23 :
    m8a_29b_odBoxOk 6
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_24 :
    m8a_29b_odBoxOk 6
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_25 :
    m8a_29b_odBoxOk 6
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_26 :
    m8a_29b_odBoxOk 6
      ⟨519, 527, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_27 :
    m8a_29b_odBoxOk 6
      ⟨527, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_28 :
    m8a_29b_odBoxOk 6
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_29 :
    m8a_29b_odBoxOk 6
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_30 :
    m8a_29b_odBoxOk 6
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_31 :
    m8a_29b_odBoxOk 6
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_32 :
    m8a_29b_odBoxOk 6
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_33 :
    m8a_29b_odBoxOk 6
      ⟨575, 591, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_34 :
    m8a_29b_odBoxOk 6
      ⟨591, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_35 :
    m8a_29b_odBoxOk 6
      ⟨607, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_36 :
    m8a_29b_odBoxOk 6
      ⟨623, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_37 :
    m8a_29b_odBoxOk 6
      ⟨639, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_38 :
    m8a_29b_odBoxOk 6
      ⟨655, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_39 :
    m8a_29b_odBoxOk 6
      ⟨671, 687, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_40 :
    m8a_29b_odBoxOk 6
      ⟨687, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_41 :
    m8a_29b_odBoxOk 6
      ⟨703, 735, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_42 :
    m8a_29b_odBoxOk 6
      ⟨735, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_43 :
    m8a_29b_odBoxOk 6
      ⟨767, 799, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_44 :
    m8a_29b_odBoxOk 6
      ⟨799, 831, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_45 :
    m8a_29b_odBoxOk 6
      ⟨831, 863, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_46 :
    m8a_29b_odBoxOk 6
      ⟨863, 895, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_47 :
    m8a_29b_odBoxOk 6
      ⟨895, 927, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_48 :
    m8a_29b_odBoxOk 6
      ⟨927, 991, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_49 :
    m8a_29b_odBoxOk 6
      ⟨991, 1055, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_50 :
    m8a_29b_odBoxOk 6
      ⟨1055, 1119, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_51 :
    m8a_29b_odBoxOk 6
      ⟨1119, 1183, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_52 :
    m8a_29b_odBoxOk 6
      ⟨1183, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_53 :
    m8a_29b_odBoxOk 6
      ⟨1247, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_54 :
    m8a_29b_odBoxOk 6
      ⟨1311, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_55 :
    m8a_29b_odBoxOk 6
      ⟨1375, 1503, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_56 :
    m8a_29b_odBoxOk 6
      ⟨1503, 1631, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_57 :
    m8a_29b_odBoxOk 6
      ⟨1631, 1759, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_58 :
    m8a_29b_odBoxOk 6
      ⟨1759, 1887, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_59 :
    m8a_29b_odBoxOk 6
      ⟨1887, 2015, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_60 :
    m8a_29b_odBoxOk 6
      ⟨2015, 2143, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_61 :
    m8a_29b_odBoxOk 6
      ⟨2143, 2271, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_62 :
    m8a_29b_odBoxOk 6
      ⟨2271, 2527, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_63 :
    m8a_29b_odBoxOk 6
      ⟨2527, 2783, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_64 :
    m8a_29b_odBoxOk 6
      ⟨2783, 3039, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od6_65 :
    m8a_29b_odBoxOk 6
      ⟨3039, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_29b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_29b_pPos m8a_29b_pNeg m8a_29b_pPosCol m8a_29b_pNegCol
      1032 1034 2535 2540 2000 6
      48 1 7 1 m8a_29b_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od6_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
