/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A34abbCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.515]x[1.28125,1.2825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7a_34abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_34abb_od6_0 :
    m7a_34abb_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_1 :
    m7a_34abb_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_2 :
    m7a_34abb_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_3 :
    m7a_34abb_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_4 :
    m7a_34abb_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_5 :
    m7a_34abb_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_6 :
    m7a_34abb_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_7 :
    m7a_34abb_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_8 :
    m7a_34abb_odBoxOk 6
      ⟨235, 236, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_9 :
    m7a_34abb_odBoxOk 6
      ⟨236, 237, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_10 :
    m7a_34abb_odBoxOk 6
      ⟨474, 475, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_11 :
    m7a_34abb_odBoxOk 6
      ⟨475, 476, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_12 :
    m7a_34abb_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_13 :
    m7a_34abb_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_14 :
    m7a_34abb_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_15 :
    m7a_34abb_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_16 :
    m7a_34abb_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_17 :
    m7a_34abb_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_18 :
    m7a_34abb_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_19 :
    m7a_34abb_odBoxOk 6
      ⟨483, 485, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_20 :
    m7a_34abb_odBoxOk 6
      ⟨485, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_21 :
    m7a_34abb_odBoxOk 6
      ⟨487, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_22 :
    m7a_34abb_odBoxOk 6
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_23 :
    m7a_34abb_odBoxOk 6
      ⟨491, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_24 :
    m7a_34abb_odBoxOk 6
      ⟨493, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_25 :
    m7a_34abb_odBoxOk 6
      ⟨495, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_26 :
    m7a_34abb_odBoxOk 6
      ⟨499, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_27 :
    m7a_34abb_odBoxOk 6
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_28 :
    m7a_34abb_odBoxOk 6
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_29 :
    m7a_34abb_odBoxOk 6
      ⟨511, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_30 :
    m7a_34abb_odBoxOk 6
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_31 :
    m7a_34abb_odBoxOk 6
      ⟨519, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_32 :
    m7a_34abb_odBoxOk 6
      ⟨523, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_33 :
    m7a_34abb_odBoxOk 6
      ⟨527, 535, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_34 :
    m7a_34abb_odBoxOk 6
      ⟨535, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_35 :
    m7a_34abb_odBoxOk 6
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_36 :
    m7a_34abb_odBoxOk 6
      ⟨551, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_37 :
    m7a_34abb_odBoxOk 6
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_38 :
    m7a_34abb_odBoxOk 6
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_39 :
    m7a_34abb_odBoxOk 6
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_40 :
    m7a_34abb_odBoxOk 6
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_41 :
    m7a_34abb_odBoxOk 6
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_42 :
    m7a_34abb_odBoxOk 6
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_43 :
    m7a_34abb_odBoxOk 6
      ⟨607, 615, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_44 :
    m7a_34abb_odBoxOk 6
      ⟨615, 631, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_45 :
    m7a_34abb_odBoxOk 6
      ⟨631, 647, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_46 :
    m7a_34abb_odBoxOk 6
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_47 :
    m7a_34abb_odBoxOk 6
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_48 :
    m7a_34abb_odBoxOk 6
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_49 :
    m7a_34abb_odBoxOk 6
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_50 :
    m7a_34abb_odBoxOk 6
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_51 :
    m7a_34abb_odBoxOk 6
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_52 :
    m7a_34abb_odBoxOk 6
      ⟨743, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_53 :
    m7a_34abb_odBoxOk 6
      ⟨759, 775, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_54 :
    m7a_34abb_odBoxOk 6
      ⟨775, 791, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_55 :
    m7a_34abb_odBoxOk 6
      ⟨791, 807, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_56 :
    m7a_34abb_odBoxOk 6
      ⟨807, 823, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_57 :
    m7a_34abb_odBoxOk 6
      ⟨823, 855, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_58 :
    m7a_34abb_odBoxOk 6
      ⟨855, 887, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_59 :
    m7a_34abb_odBoxOk 6
      ⟨887, 919, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_60 :
    m7a_34abb_odBoxOk 6
      ⟨919, 951, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_61 :
    m7a_34abb_odBoxOk 6
      ⟨951, 983, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_62 :
    m7a_34abb_odBoxOk 6
      ⟨983, 1015, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_63 :
    m7a_34abb_odBoxOk 6
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_64 :
    m7a_34abb_odBoxOk 6
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_65 :
    m7a_34abb_odBoxOk 6
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_66 :
    m7a_34abb_odBoxOk 6
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_67 :
    m7a_34abb_odBoxOk 6
      ⟨1143, 1175, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_68 :
    m7a_34abb_odBoxOk 6
      ⟨1175, 1239, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_69 :
    m7a_34abb_odBoxOk 6
      ⟨1239, 1303, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_70 :
    m7a_34abb_odBoxOk 6
      ⟨1303, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_71 :
    m7a_34abb_odBoxOk 6
      ⟨1367, 1431, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_72 :
    m7a_34abb_odBoxOk 6
      ⟨1431, 1495, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_73 :
    m7a_34abb_odBoxOk 6
      ⟨1495, 1559, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_74 :
    m7a_34abb_odBoxOk 6
      ⟨1559, 1623, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_75 :
    m7a_34abb_odBoxOk 6
      ⟨1623, 1687, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_76 :
    m7a_34abb_odBoxOk 6
      ⟨1687, 1751, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_77 :
    m7a_34abb_odBoxOk 6
      ⟨1751, 1815, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_78 :
    m7a_34abb_odBoxOk 6
      ⟨1815, 1943, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_79 :
    m7a_34abb_odBoxOk 6
      ⟨1943, 2071, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_80 :
    m7a_34abb_odBoxOk 6
      ⟨2071, 2199, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_81 :
    m7a_34abb_odBoxOk 6
      ⟨2199, 2327, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_82 :
    m7a_34abb_odBoxOk 6
      ⟨2327, 2455, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_83 :
    m7a_34abb_odBoxOk 6
      ⟨2455, 2583, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_84 :
    m7a_34abb_odBoxOk 6
      ⟨2583, 2711, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_85 :
    m7a_34abb_odBoxOk 6
      ⟨2711, 2839, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_86 :
    m7a_34abb_odBoxOk 6
      ⟨2839, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_34abb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_34abb_pPos m7a_34abb_pNeg m7a_34abb_pPosCol m7a_34abb_pNegCol
      2057 2060 5125 5130 4000 6
      48 1
      919 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_34abb_pPos m7a_34abb_pNeg m7a_34abb_pPosCol m7a_34abb_pNegCol
      2057 2060 5125 5130 4000 6
      48 1
      7 1 (m7a_34abb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_59 <|
  hr
private theorem m7a_34abb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_34abb_pPos m7a_34abb_pNeg m7a_34abb_pPosCol m7a_34abb_pNegCol
      2057 2060 5125 5130 4000 6
      48 1
      919 64 m7a_34abb_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_34abb_od6_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_34abb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_34abb_pPos m7a_34abb_pNeg m7a_34abb_pPosCol m7a_34abb_pNegCol
      2057 2060 5125 5130 4000 6
      48 1
      7 1 m7a_34abb_od6_boxes = true :=
  m7a_34abb_od6_ok_s0 <|
  m7a_34abb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
