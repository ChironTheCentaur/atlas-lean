/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbabbCore

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.386125,1.38625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t02_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbabb_od7_0 :
    m9t02_04bbabb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_1 :
    m9t02_04bbabb_odBoxOk 7
      ⟨65, 66, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_2 :
    m9t02_04bbabb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_3 :
    m9t02_04bbabb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_4 :
    m9t02_04bbabb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_5 :
    m9t02_04bbabb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_6 :
    m9t02_04bbabb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_7 :
    m9t02_04bbabb_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_8 :
    m9t02_04bbabb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_9 :
    m9t02_04bbabb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_10 :
    m9t02_04bbabb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_11 :
    m9t02_04bbabb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_12 :
    m9t02_04bbabb_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_13 :
    m9t02_04bbabb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_14 :
    m9t02_04bbabb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_15 :
    m9t02_04bbabb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_16 :
    m9t02_04bbabb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_17 :
    m9t02_04bbabb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_18 :
    m9t02_04bbabb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_19 :
    m9t02_04bbabb_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_20 :
    m9t02_04bbabb_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_21 :
    m9t02_04bbabb_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_22 :
    m9t02_04bbabb_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_23 :
    m9t02_04bbabb_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_24 :
    m9t02_04bbabb_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_25 :
    m9t02_04bbabb_odBoxOk 7
      ⟨289, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_26 :
    m9t02_04bbabb_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_27 :
    m9t02_04bbabb_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_28 :
    m9t02_04bbabb_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_29 :
    m9t02_04bbabb_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_30 :
    m9t02_04bbabb_odBoxOk 7
      ⟨299, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_31 :
    m9t02_04bbabb_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_32 :
    m9t02_04bbabb_odBoxOk 7
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_33 :
    m9t02_04bbabb_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_34 :
    m9t02_04bbabb_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_35 :
    m9t02_04bbabb_odBoxOk 7
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_36 :
    m9t02_04bbabb_odBoxOk 7
      ⟨323, 327, 32, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_37 :
    m9t02_04bbabb_odBoxOk 7
      ⟨327, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_38 :
    m9t02_04bbabb_odBoxOk 7
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_39 :
    m9t02_04bbabb_odBoxOk 7
      ⟨343, 351, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_40 :
    m9t02_04bbabb_odBoxOk 7
      ⟨351, 359, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_41 :
    m9t02_04bbabb_odBoxOk 7
      ⟨359, 367, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_42 :
    m9t02_04bbabb_odBoxOk 7
      ⟨367, 375, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_43 :
    m9t02_04bbabb_odBoxOk 7
      ⟨375, 383, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_44 :
    m9t02_04bbabb_odBoxOk 7
      ⟨383, 391, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_45 :
    m9t02_04bbabb_odBoxOk 7
      ⟨391, 399, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_46 :
    m9t02_04bbabb_odBoxOk 7
      ⟨399, 407, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_47 :
    m9t02_04bbabb_odBoxOk 7
      ⟨407, 423, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_48 :
    m9t02_04bbabb_odBoxOk 7
      ⟨423, 439, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_49 :
    m9t02_04bbabb_odBoxOk 7
      ⟨439, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_50 :
    m9t02_04bbabb_odBoxOk 7
      ⟨455, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_51 :
    m9t02_04bbabb_odBoxOk 7
      ⟨471, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_52 :
    m9t02_04bbabb_odBoxOk 7
      ⟨487, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_53 :
    m9t02_04bbabb_odBoxOk 7
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_54 :
    m9t02_04bbabb_odBoxOk 7
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_55 :
    m9t02_04bbabb_odBoxOk 7
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_56 :
    m9t02_04bbabb_odBoxOk 7
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_57 :
    m9t02_04bbabb_odBoxOk 7
      ⟨567, 583, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_58 :
    m9t02_04bbabb_odBoxOk 7
      ⟨583, 599, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_59 :
    m9t02_04bbabb_odBoxOk 7
      ⟨599, 615, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_60 :
    m9t02_04bbabb_odBoxOk 7
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_61 :
    m9t02_04bbabb_odBoxOk 7
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_62 :
    m9t02_04bbabb_odBoxOk 7
      ⟨647, 663, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_63 :
    m9t02_04bbabb_odBoxOk 7
      ⟨663, 695, 32, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_64 :
    m9t02_04bbabb_odBoxOk 7
      ⟨695, 727, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_65 :
    m9t02_04bbabb_odBoxOk 7
      ⟨727, 759, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_66 :
    m9t02_04bbabb_odBoxOk 7
      ⟨759, 791, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_67 :
    m9t02_04bbabb_odBoxOk 7
      ⟨791, 823, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_68 :
    m9t02_04bbabb_odBoxOk 7
      ⟨823, 855, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_69 :
    m9t02_04bbabb_odBoxOk 7
      ⟨855, 887, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_70 :
    m9t02_04bbabb_odBoxOk 7
      ⟨887, 919, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_71 :
    m9t02_04bbabb_odBoxOk 7
      ⟨919, 951, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_72 :
    m9t02_04bbabb_odBoxOk 7
      ⟨951, 983, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_73 :
    m9t02_04bbabb_odBoxOk 7
      ⟨983, 1015, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_74 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1015, 1047, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_75 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1047, 1079, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_76 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1079, 1143, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_77 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1143, 1207, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_78 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1207, 1271, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_79 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1271, 1335, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_80 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1335, 1399, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_81 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1399, 1463, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_82 :
    m9t02_04bbabb_odBoxOk 7
      ⟨1463, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbabb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 7
      48 1
      615 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 7
      48 1
      8 1 (m9t02_04bbabb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_59 <|
  hr
private theorem m9t02_04bbabb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 7
      48 1
      615 32 m9t02_04bbabb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbabb_od7_82 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04bbabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbabb_pPos m9t02_04bbabb_pNeg m9t02_04bbabb_pPosCol m9t02_04bbabb_pNegCol
      4135 4136 11089 11090 8000 7
      48 1
      8 1 m9t02_04bbabb_od7_boxes = true :=
  m9t02_04bbabb_od7_ok_s0 <|
  m9t02_04bbabb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
