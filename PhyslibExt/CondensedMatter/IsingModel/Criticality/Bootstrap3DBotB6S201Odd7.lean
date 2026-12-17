/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S201Core

/-!
# Mixed Odd Chunk 7 for `[0.517,0.5177]x[1.3945,1.395]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6s2_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_01_od7_0 :
    b6s2_01_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_1 :
    b6s2_01_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_2 :
    b6s2_01_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_3 :
    b6s2_01_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_4 :
    b6s2_01_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_5 :
    b6s2_01_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_6 :
    b6s2_01_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_7 :
    b6s2_01_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_8 :
    b6s2_01_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_9 :
    b6s2_01_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_10 :
    b6s2_01_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_11 :
    b6s2_01_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_12 :
    b6s2_01_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_13 :
    b6s2_01_odBoxOk 7
      ⟨281, 282, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_14 :
    b6s2_01_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_15 :
    b6s2_01_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_16 :
    b6s2_01_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_17 :
    b6s2_01_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_18 :
    b6s2_01_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_19 :
    b6s2_01_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_20 :
    b6s2_01_odBoxOk 7
      ⟨570, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_21 :
    b6s2_01_odBoxOk 7
      ⟨571, 572, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_22 :
    b6s2_01_odBoxOk 7
      ⟨286, 287, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_23 :
    b6s2_01_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_24 :
    b6s2_01_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_25 :
    b6s2_01_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_26 :
    b6s2_01_odBoxOk 7
      ⟨145, 146, 16, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_27 :
    b6s2_01_odBoxOk 7
      ⟨146, 147, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_28 :
    b6s2_01_odBoxOk 7
      ⟨147, 148, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_29 :
    b6s2_01_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_30 :
    b6s2_01_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_31 :
    b6s2_01_odBoxOk 7
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_32 :
    b6s2_01_odBoxOk 7
      ⟨151, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_33 :
    b6s2_01_odBoxOk 7
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_34 :
    b6s2_01_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_35 :
    b6s2_01_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_36 :
    b6s2_01_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_37 :
    b6s2_01_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_38 :
    b6s2_01_odBoxOk 7
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_39 :
    b6s2_01_odBoxOk 7
      ⟨165, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_40 :
    b6s2_01_odBoxOk 7
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_41 :
    b6s2_01_odBoxOk 7
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_42 :
    b6s2_01_odBoxOk 7
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_43 :
    b6s2_01_odBoxOk 7
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_44 :
    b6s2_01_odBoxOk 7
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_45 :
    b6s2_01_odBoxOk 7
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_46 :
    b6s2_01_odBoxOk 7
      ⟨193, 197, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_47 :
    b6s2_01_odBoxOk 7
      ⟨197, 201, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_48 :
    b6s2_01_odBoxOk 7
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_49 :
    b6s2_01_odBoxOk 7
      ⟨205, 213, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_50 :
    b6s2_01_odBoxOk 7
      ⟨213, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_51 :
    b6s2_01_odBoxOk 7
      ⟨221, 229, 16, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_52 :
    b6s2_01_odBoxOk 7
      ⟨229, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_53 :
    b6s2_01_odBoxOk 7
      ⟨237, 245, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_54 :
    b6s2_01_odBoxOk 7
      ⟨245, 253, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_55 :
    b6s2_01_odBoxOk 7
      ⟨253, 261, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_56 :
    b6s2_01_odBoxOk 7
      ⟨261, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_57 :
    b6s2_01_odBoxOk 7
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_58 :
    b6s2_01_odBoxOk 7
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_59 :
    b6s2_01_odBoxOk 7
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_60 :
    b6s2_01_odBoxOk 7
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_61 :
    b6s2_01_odBoxOk 7
      ⟨301, 309, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_62 :
    b6s2_01_odBoxOk 7
      ⟨309, 317, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_63 :
    b6s2_01_odBoxOk 7
      ⟨317, 325, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_64 :
    b6s2_01_odBoxOk 7
      ⟨325, 341, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_65 :
    b6s2_01_odBoxOk 7
      ⟨341, 357, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_66 :
    b6s2_01_odBoxOk 7
      ⟨357, 373, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_67 :
    b6s2_01_odBoxOk 7
      ⟨373, 389, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_68 :
    b6s2_01_odBoxOk 7
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_69 :
    b6s2_01_odBoxOk 7
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_70 :
    b6s2_01_odBoxOk 7
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_71 :
    b6s2_01_odBoxOk 7
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_72 :
    b6s2_01_odBoxOk 7
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_73 :
    b6s2_01_odBoxOk 7
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_74 :
    b6s2_01_odBoxOk 7
      ⟨485, 501, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_75 :
    b6s2_01_odBoxOk 7
      ⟨501, 517, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_76 :
    b6s2_01_odBoxOk 7
      ⟨517, 533, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_77 :
    b6s2_01_odBoxOk 7
      ⟨533, 549, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_78 :
    b6s2_01_odBoxOk 7
      ⟨549, 581, 16, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_79 :
    b6s2_01_odBoxOk 7
      ⟨581, 613, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_80 :
    b6s2_01_odBoxOk 7
      ⟨613, 645, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_81 :
    b6s2_01_odBoxOk 7
      ⟨645, 677, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_82 :
    b6s2_01_odBoxOk 7
      ⟨677, 709, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_83 :
    b6s2_01_odBoxOk 7
      ⟨1418, 1477, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_84 :
    b6s2_01_odBoxOk 7
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_01_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_pPos b6s2_01_pNeg b6s2_01_pPosCol b6s2_01_pNegCol
      5170 5177 13945 13950 10000 7
      48 1
      293 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_pPos b6s2_01_pNeg b6s2_01_pPosCol b6s2_01_pNegCol
      5170 5177 13945 13950 10000 7
      48 1
      8 1 (b6s2_01_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_59 <|
  hr
private theorem b6s2_01_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_pPos b6s2_01_pNeg b6s2_01_pPosCol b6s2_01_pNegCol
      5170 5177 13945 13950 10000 7
      48 1
      293 16 b6s2_01_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_01_od7_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_01_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_01_pPos b6s2_01_pNeg b6s2_01_pPosCol b6s2_01_pNegCol
      5170 5177 13945 13950 10000 7
      48 1
      8 1 b6s2_01_od7_boxes = true :=
  b6s2_01_od7_ok_s0 <|
  b6s2_01_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
