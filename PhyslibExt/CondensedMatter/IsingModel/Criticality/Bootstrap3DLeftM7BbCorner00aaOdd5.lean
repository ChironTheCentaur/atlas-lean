/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00aaCore

/-!
# Mixed Odd Chunk 5 for `[0.5135,0.51425]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7bbco_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aa_od5_0 :
    m7bbco_00aa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_1 :
    m7bbco_00aa_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_2 :
    m7bbco_00aa_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_3 :
    m7bbco_00aa_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_4 :
    m7bbco_00aa_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_5 :
    m7bbco_00aa_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_6 :
    m7bbco_00aa_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_7 :
    m7bbco_00aa_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_8 :
    m7bbco_00aa_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_9 :
    m7bbco_00aa_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_10 :
    m7bbco_00aa_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_11 :
    m7bbco_00aa_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_12 :
    m7bbco_00aa_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_13 :
    m7bbco_00aa_odBoxOk 5
      ⟨205, 206, 32, 42, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_14 :
    m7bbco_00aa_odBoxOk 5
      ⟨206, 207, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_15 :
    m7bbco_00aa_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_16 :
    m7bbco_00aa_odBoxOk 5
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_17 :
    m7bbco_00aa_odBoxOk 5
      ⟨417, 419, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_18 :
    m7bbco_00aa_odBoxOk 5
      ⟨419, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_19 :
    m7bbco_00aa_odBoxOk 5
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_20 :
    m7bbco_00aa_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_21 :
    m7bbco_00aa_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_22 :
    m7bbco_00aa_odBoxOk 5
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_23 :
    m7bbco_00aa_odBoxOk 5
      ⟨429, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_24 :
    m7bbco_00aa_odBoxOk 5
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_25 :
    m7bbco_00aa_odBoxOk 5
      ⟨433, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_26 :
    m7bbco_00aa_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_27 :
    m7bbco_00aa_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_28 :
    m7bbco_00aa_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_29 :
    m7bbco_00aa_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_30 :
    m7bbco_00aa_odBoxOk 5
      ⟨443, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_31 :
    m7bbco_00aa_odBoxOk 5
      ⟨445, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_32 :
    m7bbco_00aa_odBoxOk 5
      ⟨447, 449, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_33 :
    m7bbco_00aa_odBoxOk 5
      ⟨449, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_34 :
    m7bbco_00aa_odBoxOk 5
      ⟨451, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_35 :
    m7bbco_00aa_odBoxOk 5
      ⟨453, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_36 :
    m7bbco_00aa_odBoxOk 5
      ⟨455, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_37 :
    m7bbco_00aa_odBoxOk 5
      ⟨457, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_38 :
    m7bbco_00aa_odBoxOk 5
      ⟨459, 461, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_39 :
    m7bbco_00aa_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_40 :
    m7bbco_00aa_odBoxOk 5
      ⟨463, 467, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_41 :
    m7bbco_00aa_odBoxOk 5
      ⟨467, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_42 :
    m7bbco_00aa_odBoxOk 5
      ⟨471, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_43 :
    m7bbco_00aa_odBoxOk 5
      ⟨475, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_44 :
    m7bbco_00aa_odBoxOk 5
      ⟨479, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_45 :
    m7bbco_00aa_odBoxOk 5
      ⟨483, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_46 :
    m7bbco_00aa_odBoxOk 5
      ⟨487, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_47 :
    m7bbco_00aa_odBoxOk 5
      ⟨495, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_48 :
    m7bbco_00aa_odBoxOk 5
      ⟨503, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_49 :
    m7bbco_00aa_odBoxOk 5
      ⟨511, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_50 :
    m7bbco_00aa_odBoxOk 5
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_51 :
    m7bbco_00aa_odBoxOk 5
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_52 :
    m7bbco_00aa_odBoxOk 5
      ⟨535, 543, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_53 :
    m7bbco_00aa_odBoxOk 5
      ⟨543, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_54 :
    m7bbco_00aa_odBoxOk 5
      ⟨559, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_55 :
    m7bbco_00aa_odBoxOk 5
      ⟨575, 591, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_56 :
    m7bbco_00aa_odBoxOk 5
      ⟨591, 607, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_57 :
    m7bbco_00aa_odBoxOk 5
      ⟨607, 623, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_58 :
    m7bbco_00aa_odBoxOk 5
      ⟨623, 639, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_59 :
    m7bbco_00aa_odBoxOk 5
      ⟨639, 655, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_60 :
    m7bbco_00aa_odBoxOk 5
      ⟨655, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_61 :
    m7bbco_00aa_odBoxOk 5
      ⟨687, 719, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_62 :
    m7bbco_00aa_odBoxOk 5
      ⟨719, 751, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_63 :
    m7bbco_00aa_odBoxOk 5
      ⟨751, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_64 :
    m7bbco_00aa_odBoxOk 5
      ⟨783, 815, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_65 :
    m7bbco_00aa_odBoxOk 5
      ⟨815, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_66 :
    m7bbco_00aa_odBoxOk 5
      ⟨847, 879, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_67 :
    m7bbco_00aa_odBoxOk 5
      ⟨879, 911, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_68 :
    m7bbco_00aa_odBoxOk 5
      ⟨911, 943, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_69 :
    m7bbco_00aa_odBoxOk 5
      ⟨943, 1007, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_70 :
    m7bbco_00aa_odBoxOk 5
      ⟨1007, 1071, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_71 :
    m7bbco_00aa_odBoxOk 5
      ⟨1071, 1135, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_72 :
    m7bbco_00aa_odBoxOk 5
      ⟨1135, 1199, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_73 :
    m7bbco_00aa_odBoxOk 5
      ⟨1199, 1263, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_74 :
    m7bbco_00aa_odBoxOk 5
      ⟨1263, 1327, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_75 :
    m7bbco_00aa_odBoxOk 5
      ⟨1327, 1391, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_76 :
    m7bbco_00aa_odBoxOk 5
      ⟨1391, 1455, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_77 :
    m7bbco_00aa_odBoxOk 5
      ⟨1455, 1519, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_78 :
    m7bbco_00aa_odBoxOk 5
      ⟨1519, 1647, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_79 :
    m7bbco_00aa_odBoxOk 5
      ⟨1647, 1775, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_80 :
    m7bbco_00aa_odBoxOk 5
      ⟨1775, 1903, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_81 :
    m7bbco_00aa_odBoxOk 5
      ⟨1903, 2031, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_82 :
    m7bbco_00aa_odBoxOk 5
      ⟨2031, 2159, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_83 :
    m7bbco_00aa_odBoxOk 5
      ⟨2159, 2287, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_84 :
    m7bbco_00aa_odBoxOk 5
      ⟨2287, 2415, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_85 :
    m7bbco_00aa_odBoxOk 5
      ⟨2415, 2543, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_86 :
    m7bbco_00aa_odBoxOk 5
      ⟨2543, 2671, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_87 :
    m7bbco_00aa_odBoxOk 5
      ⟨2671, 2927, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_88 :
    m7bbco_00aa_odBoxOk 5
      ⟨2927, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 5
      48 1
      655 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 5
      48 1
      6 1 (m7bbco_00aa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_59 <|
  hr
private theorem m7bbco_00aa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 5
      48 1
      655 64 m7bbco_00aa_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aa_od5_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00aa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aa_pPos m7bbco_00aa_pNeg m7bbco_00aa_pPosCol m7bbco_00aa_pNegCol
      4108 4114 10830 10845 8000 5
      48 1
      6 1 m7bbco_00aa_od5_boxes = true :=
  m7bbco_00aa_od5_ok_s0 <|
  m7bbco_00aa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
