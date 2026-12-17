/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405abCore

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.5184]x[1.345,1.3475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b4_05ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_05ab_od7_0 :
    b4_05ab_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_1 :
    b4_05ab_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_2 :
    b4_05ab_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_3 :
    b4_05ab_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_4 :
    b4_05ab_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_5 :
    b4_05ab_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_6 :
    b4_05ab_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_7 :
    b4_05ab_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_8 :
    b4_05ab_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_9 :
    b4_05ab_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_10 :
    b4_05ab_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_11 :
    b4_05ab_odBoxOk 7
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_12 :
    b4_05ab_odBoxOk 7
      ⟨273, 274, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_13 :
    b4_05ab_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_14 :
    b4_05ab_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_15 :
    b4_05ab_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_16 :
    b4_05ab_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_17 :
    b4_05ab_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_18 :
    b4_05ab_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_19 :
    b4_05ab_odBoxOk 7
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_20 :
    b4_05ab_odBoxOk 7
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_21 :
    b4_05ab_odBoxOk 7
      ⟨141, 142, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_22 :
    b4_05ab_odBoxOk 7
      ⟨142, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_23 :
    b4_05ab_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_24 :
    b4_05ab_odBoxOk 7
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_25 :
    b4_05ab_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_26 :
    b4_05ab_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_27 :
    b4_05ab_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_28 :
    b4_05ab_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_29 :
    b4_05ab_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_30 :
    b4_05ab_odBoxOk 7
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_31 :
    b4_05ab_odBoxOk 7
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_32 :
    b4_05ab_odBoxOk 7
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_33 :
    b4_05ab_odBoxOk 7
      ⟨153, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_34 :
    b4_05ab_odBoxOk 7
      ⟨155, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_35 :
    b4_05ab_odBoxOk 7
      ⟨157, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_36 :
    b4_05ab_odBoxOk 7
      ⟨159, 161, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_37 :
    b4_05ab_odBoxOk 7
      ⟨161, 163, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_38 :
    b4_05ab_odBoxOk 7
      ⟨163, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_39 :
    b4_05ab_odBoxOk 7
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_40 :
    b4_05ab_odBoxOk 7
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_41 :
    b4_05ab_odBoxOk 7
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_42 :
    b4_05ab_odBoxOk 7
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_43 :
    b4_05ab_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_44 :
    b4_05ab_odBoxOk 7
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_45 :
    b4_05ab_odBoxOk 7
      ⟨177, 179, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_46 :
    b4_05ab_odBoxOk 7
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_47 :
    b4_05ab_odBoxOk 7
      ⟨181, 185, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_48 :
    b4_05ab_odBoxOk 7
      ⟨185, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_49 :
    b4_05ab_odBoxOk 7
      ⟨189, 193, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_50 :
    b4_05ab_odBoxOk 7
      ⟨193, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_51 :
    b4_05ab_odBoxOk 7
      ⟨197, 201, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_52 :
    b4_05ab_odBoxOk 7
      ⟨201, 205, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_53 :
    b4_05ab_odBoxOk 7
      ⟨205, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_54 :
    b4_05ab_odBoxOk 7
      ⟨209, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_55 :
    b4_05ab_odBoxOk 7
      ⟨213, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_56 :
    b4_05ab_odBoxOk 7
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_57 :
    b4_05ab_odBoxOk 7
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_58 :
    b4_05ab_odBoxOk 7
      ⟨225, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_59 :
    b4_05ab_odBoxOk 7
      ⟨229, 237, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_60 :
    b4_05ab_odBoxOk 7
      ⟨237, 245, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_61 :
    b4_05ab_odBoxOk 7
      ⟨245, 253, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_62 :
    b4_05ab_odBoxOk 7
      ⟨253, 261, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_63 :
    b4_05ab_odBoxOk 7
      ⟨261, 269, 16, 32, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_64 :
    b4_05ab_odBoxOk 7
      ⟨269, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_65 :
    b4_05ab_odBoxOk 7
      ⟨277, 285, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_66 :
    b4_05ab_odBoxOk 7
      ⟨285, 293, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_67 :
    b4_05ab_odBoxOk 7
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_68 :
    b4_05ab_odBoxOk 7
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_69 :
    b4_05ab_odBoxOk 7
      ⟨309, 325, 16, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_70 :
    b4_05ab_odBoxOk 7
      ⟨325, 341, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_71 :
    b4_05ab_odBoxOk 7
      ⟨341, 357, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_72 :
    b4_05ab_odBoxOk 7
      ⟨357, 373, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_73 :
    b4_05ab_odBoxOk 7
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_74 :
    b4_05ab_odBoxOk 7
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_75 :
    b4_05ab_odBoxOk 7
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_76 :
    b4_05ab_odBoxOk 7
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_77 :
    b4_05ab_odBoxOk 7
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_78 :
    b4_05ab_odBoxOk 7
      ⟨453, 485, 16, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_79 :
    b4_05ab_odBoxOk 7
      ⟨485, 517, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_80 :
    b4_05ab_odBoxOk 7
      ⟨517, 549, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_81 :
    b4_05ab_odBoxOk 7
      ⟨549, 581, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_82 :
    b4_05ab_odBoxOk 7
      ⟨581, 613, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_83 :
    b4_05ab_odBoxOk 7
      ⟨613, 645, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_84 :
    b4_05ab_odBoxOk 7
      ⟨645, 677, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_85 :
    b4_05ab_odBoxOk 7
      ⟨677, 709, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_86 :
    b4_05ab_odBoxOk 7
      ⟨709, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_05ab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 7
      48 1
      237 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 7
      48 1
      8 1 (b4_05ab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_59 <|
  hr
private theorem b4_05ab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 7
      48 1
      237 16 b4_05ab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_05ab_od7_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_05ab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05ab_pPos b4_05ab_pNeg b4_05ab_pPosCol b4_05ab_pNegCol
      5177 5184 13450 13475 10000 7
      48 1
      8 1 b4_05ab_od7_boxes = true :=
  b4_05ab_od7_ok_s0 <|
  b4_05ab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
