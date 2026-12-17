/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A28abbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.514625]x[1.25125,1.2525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7a_28abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_28abba_od6_0 :
    m7a_28abba_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_1 :
    m7a_28abba_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_2 :
    m7a_28abba_odBoxOk 6
      ⟨114, 115, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_3 :
    m7a_28abba_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_4 :
    m7a_28abba_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_5 :
    m7a_28abba_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_6 :
    m7a_28abba_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_7 :
    m7a_28abba_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_8 :
    m7a_28abba_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_9 :
    m7a_28abba_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_10 :
    m7a_28abba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_11 :
    m7a_28abba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_12 :
    m7a_28abba_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_13 :
    m7a_28abba_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_14 :
    m7a_28abba_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_15 :
    m7a_28abba_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_16 :
    m7a_28abba_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_17 :
    m7a_28abba_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_18 :
    m7a_28abba_odBoxOk 6
      ⟨245, 247, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_19 :
    m7a_28abba_odBoxOk 6
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_20 :
    m7a_28abba_odBoxOk 6
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_21 :
    m7a_28abba_odBoxOk 6
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_22 :
    m7a_28abba_odBoxOk 6
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_23 :
    m7a_28abba_odBoxOk 6
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_24 :
    m7a_28abba_odBoxOk 6
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_25 :
    m7a_28abba_odBoxOk 6
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_26 :
    m7a_28abba_odBoxOk 6
      ⟨261, 265, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_27 :
    m7a_28abba_odBoxOk 6
      ⟨265, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_28 :
    m7a_28abba_odBoxOk 6
      ⟨269, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_29 :
    m7a_28abba_odBoxOk 6
      ⟨273, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_30 :
    m7a_28abba_odBoxOk 6
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_31 :
    m7a_28abba_odBoxOk 6
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_32 :
    m7a_28abba_odBoxOk 6
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_33 :
    m7a_28abba_odBoxOk 6
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_34 :
    m7a_28abba_odBoxOk 6
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_35 :
    m7a_28abba_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_36 :
    m7a_28abba_odBoxOk 6
      ⟨301, 305, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_37 :
    m7a_28abba_odBoxOk 6
      ⟨305, 313, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_38 :
    m7a_28abba_odBoxOk 6
      ⟨313, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_39 :
    m7a_28abba_odBoxOk 6
      ⟨321, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_40 :
    m7a_28abba_odBoxOk 6
      ⟨329, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_41 :
    m7a_28abba_odBoxOk 6
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_42 :
    m7a_28abba_odBoxOk 6
      ⟨345, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_43 :
    m7a_28abba_odBoxOk 6
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_44 :
    m7a_28abba_odBoxOk 6
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_45 :
    m7a_28abba_odBoxOk 6
      ⟨369, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_46 :
    m7a_28abba_odBoxOk 6
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_47 :
    m7a_28abba_odBoxOk 6
      ⟨385, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_48 :
    m7a_28abba_odBoxOk 6
      ⟨393, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_49 :
    m7a_28abba_odBoxOk 6
      ⟨401, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_50 :
    m7a_28abba_odBoxOk 6
      ⟨409, 425, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_51 :
    m7a_28abba_odBoxOk 6
      ⟨425, 441, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_52 :
    m7a_28abba_odBoxOk 6
      ⟨441, 457, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_53 :
    m7a_28abba_odBoxOk 6
      ⟨457, 473, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_54 :
    m7a_28abba_odBoxOk 6
      ⟨473, 489, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_55 :
    m7a_28abba_odBoxOk 6
      ⟨489, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_56 :
    m7a_28abba_odBoxOk 6
      ⟨505, 521, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_57 :
    m7a_28abba_odBoxOk 6
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_58 :
    m7a_28abba_odBoxOk 6
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_59 :
    m7a_28abba_odBoxOk 6
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_60 :
    m7a_28abba_odBoxOk 6
      ⟨569, 585, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_61 :
    m7a_28abba_odBoxOk 6
      ⟨585, 617, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_62 :
    m7a_28abba_odBoxOk 6
      ⟨617, 649, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_63 :
    m7a_28abba_odBoxOk 6
      ⟨649, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_64 :
    m7a_28abba_odBoxOk 6
      ⟨681, 713, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_65 :
    m7a_28abba_odBoxOk 6
      ⟨713, 745, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_66 :
    m7a_28abba_odBoxOk 6
      ⟨745, 777, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_67 :
    m7a_28abba_odBoxOk 6
      ⟨777, 809, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_68 :
    m7a_28abba_odBoxOk 6
      ⟨809, 841, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_69 :
    m7a_28abba_odBoxOk 6
      ⟨841, 873, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_70 :
    m7a_28abba_odBoxOk 6
      ⟨873, 905, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_71 :
    m7a_28abba_odBoxOk 6
      ⟨905, 969, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_72 :
    m7a_28abba_odBoxOk 6
      ⟨969, 1033, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_73 :
    m7a_28abba_odBoxOk 6
      ⟨1033, 1097, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_74 :
    m7a_28abba_odBoxOk 6
      ⟨1097, 1161, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_75 :
    m7a_28abba_odBoxOk 6
      ⟨1161, 1225, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_76 :
    m7a_28abba_odBoxOk 6
      ⟨1225, 1289, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_77 :
    m7a_28abba_odBoxOk 6
      ⟨1289, 1353, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_78 :
    m7a_28abba_odBoxOk 6
      ⟨1353, 1417, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_79 :
    m7a_28abba_odBoxOk 6
      ⟨2834, 2953, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_80 :
    m7a_28abba_odBoxOk 6
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_28abba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28abba_pPos m7a_28abba_pNeg m7a_28abba_pPosCol m7a_28abba_pNegCol
      4114 4117 10010 10020 8000 6
      48 1
      569 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28abba_pPos m7a_28abba_pNeg m7a_28abba_pPosCol m7a_28abba_pNegCol
      4114 4117 10010 10020 8000 6
      48 1
      7 1 (m7a_28abba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_59 <|
  hr
private theorem m7a_28abba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28abba_pPos m7a_28abba_pNeg m7a_28abba_pPosCol m7a_28abba_pNegCol
      4114 4117 10010 10020 8000 6
      48 1
      569 32 m7a_28abba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_28abba_od6_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_28abba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_28abba_pPos m7a_28abba_pNeg m7a_28abba_pPosCol m7a_28abba_pNegCol
      4114 4117 10010 10020 8000 6
      48 1
      7 1 m7a_28abba_od6_boxes = true :=
  m7a_28abba_od6_ok_s0 <|
  m7a_28abba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
