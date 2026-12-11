/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0507bCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t05_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_07b_od7_0 :
    m9t05_07b_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_1 :
    m9t05_07b_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_2 :
    m9t05_07b_odBoxOk 7
      ⟨66, 67, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_3 :
    m9t05_07b_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_4 :
    m9t05_07b_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_5 :
    m9t05_07b_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_6 :
    m9t05_07b_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_7 :
    m9t05_07b_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_8 :
    m9t05_07b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_9 :
    m9t05_07b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_10 :
    m9t05_07b_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_11 :
    m9t05_07b_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_12 :
    m9t05_07b_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_13 :
    m9t05_07b_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_14 :
    m9t05_07b_odBoxOk 7
      ⟨563, 564, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_15 :
    m9t05_07b_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_16 :
    m9t05_07b_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_17 :
    m9t05_07b_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_18 :
    m9t05_07b_odBoxOk 7
      ⟨1131, 1133, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_19 :
    m9t05_07b_odBoxOk 7
      ⟨1133, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_20 :
    m9t05_07b_odBoxOk 7
      ⟨1135, 1137, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_21 :
    m9t05_07b_odBoxOk 7
      ⟨1137, 1141, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_22 :
    m9t05_07b_odBoxOk 7
      ⟨1141, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_23 :
    m9t05_07b_odBoxOk 7
      ⟨1145, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_24 :
    m9t05_07b_odBoxOk 7
      ⟨1149, 1157, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_25 :
    m9t05_07b_odBoxOk 7
      ⟨1157, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_26 :
    m9t05_07b_odBoxOk 7
      ⟨1165, 1173, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_27 :
    m9t05_07b_odBoxOk 7
      ⟨1173, 1181, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_28 :
    m9t05_07b_odBoxOk 7
      ⟨1181, 1197, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_29 :
    m9t05_07b_odBoxOk 7
      ⟨1197, 1213, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_30 :
    m9t05_07b_odBoxOk 7
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_31 :
    m9t05_07b_odBoxOk 7
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_32 :
    m9t05_07b_odBoxOk 7
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_33 :
    m9t05_07b_odBoxOk 7
      ⟨1261, 1293, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_34 :
    m9t05_07b_odBoxOk 7
      ⟨1293, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_35 :
    m9t05_07b_odBoxOk 7
      ⟨1325, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_36 :
    m9t05_07b_odBoxOk 7
      ⟨1357, 1389, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_37 :
    m9t05_07b_odBoxOk 7
      ⟨1389, 1421, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_38 :
    m9t05_07b_odBoxOk 7
      ⟨1421, 1453, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_39 :
    m9t05_07b_odBoxOk 7
      ⟨1453, 1485, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_40 :
    m9t05_07b_odBoxOk 7
      ⟨1485, 1549, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_41 :
    m9t05_07b_odBoxOk 7
      ⟨1549, 1613, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_42 :
    m9t05_07b_odBoxOk 7
      ⟨1613, 1677, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_43 :
    m9t05_07b_odBoxOk 7
      ⟨1677, 1741, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_44 :
    m9t05_07b_odBoxOk 7
      ⟨1741, 1805, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_45 :
    m9t05_07b_odBoxOk 7
      ⟨1805, 1869, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_46 :
    m9t05_07b_odBoxOk 7
      ⟨1869, 1933, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_47 :
    m9t05_07b_odBoxOk 7
      ⟨1933, 1997, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_48 :
    m9t05_07b_odBoxOk 7
      ⟨1997, 2061, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_49 :
    m9t05_07b_odBoxOk 7
      ⟨2061, 2125, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_50 :
    m9t05_07b_odBoxOk 7
      ⟨2125, 2189, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_51 :
    m9t05_07b_odBoxOk 7
      ⟨2189, 2317, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_52 :
    m9t05_07b_odBoxOk 7
      ⟨2317, 2445, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_53 :
    m9t05_07b_odBoxOk 7
      ⟨2445, 2573, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_54 :
    m9t05_07b_odBoxOk 7
      ⟨2573, 2701, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_55 :
    m9t05_07b_odBoxOk 7
      ⟨2701, 2829, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_56 :
    m9t05_07b_odBoxOk 7
      ⟨2829, 2957, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_57 :
    m9t05_07b_odBoxOk 7
      ⟨2957, 3085, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_58 :
    m9t05_07b_odBoxOk 7
      ⟨3085, 3213, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_59 :
    m9t05_07b_odBoxOk 7
      ⟨3213, 3341, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_60 :
    m9t05_07b_odBoxOk 7
      ⟨3341, 3469, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_61 :
    m9t05_07b_odBoxOk 7
      ⟨3469, 3597, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_62 :
    m9t05_07b_odBoxOk 7
      ⟨3597, 3853, 128, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_63 :
    m9t05_07b_odBoxOk 7
      ⟨3853, 4109, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_64 :
    m9t05_07b_odBoxOk 7
      ⟨4109, 4365, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_65 :
    m9t05_07b_odBoxOk 7
      ⟨4365, 4621, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_66 :
    m9t05_07b_odBoxOk 7
      ⟨4621, 4877, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_67 :
    m9t05_07b_odBoxOk 7
      ⟨4877, 5133, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_68 :
    m9t05_07b_odBoxOk 7
      ⟨5133, 5389, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_69 :
    m9t05_07b_odBoxOk 7
      ⟨5389, 5645, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_70 :
    m9t05_07b_odBoxOk 7
      ⟨11290, 11789, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od7_71 :
    m9t05_07b_odBoxOk 7
      ⟨11789, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_07b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 7
      48 1 8 1 m9t05_07b_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od7_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
