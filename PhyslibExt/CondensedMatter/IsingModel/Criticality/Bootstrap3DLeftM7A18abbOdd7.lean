/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18abbCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.20125,1.2025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7a_18abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18abb_od7_0 :
    m7a_18abb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_1 :
    m7a_18abb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_2 :
    m7a_18abb_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_3 :
    m7a_18abb_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_4 :
    m7a_18abb_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_5 :
    m7a_18abb_odBoxOk 7
      ⟨268, 269, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_6 :
    m7a_18abb_odBoxOk 7
      ⟨269, 270, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_7 :
    m7a_18abb_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_8 :
    m7a_18abb_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_9 :
    m7a_18abb_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_10 :
    m7a_18abb_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_11 :
    m7a_18abb_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_12 :
    m7a_18abb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_13 :
    m7a_18abb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_14 :
    m7a_18abb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_15 :
    m7a_18abb_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_16 :
    m7a_18abb_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_17 :
    m7a_18abb_odBoxOk 7
      ⟨140, 141, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_18 :
    m7a_18abb_odBoxOk 7
      ⟨141, 142, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_19 :
    m7a_18abb_odBoxOk 7
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_20 :
    m7a_18abb_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_21 :
    m7a_18abb_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_22 :
    m7a_18abb_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_23 :
    m7a_18abb_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_24 :
    m7a_18abb_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_25 :
    m7a_18abb_odBoxOk 7
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_26 :
    m7a_18abb_odBoxOk 7
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_27 :
    m7a_18abb_odBoxOk 7
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_28 :
    m7a_18abb_odBoxOk 7
      ⟨151, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_29 :
    m7a_18abb_odBoxOk 7
      ⟨153, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_30 :
    m7a_18abb_odBoxOk 7
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_31 :
    m7a_18abb_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_32 :
    m7a_18abb_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_33 :
    m7a_18abb_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_34 :
    m7a_18abb_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_35 :
    m7a_18abb_odBoxOk 7
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_36 :
    m7a_18abb_odBoxOk 7
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_37 :
    m7a_18abb_odBoxOk 7
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_38 :
    m7a_18abb_odBoxOk 7
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_39 :
    m7a_18abb_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_40 :
    m7a_18abb_odBoxOk 7
      ⟨175, 179, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_41 :
    m7a_18abb_odBoxOk 7
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_42 :
    m7a_18abb_odBoxOk 7
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_43 :
    m7a_18abb_odBoxOk 7
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_44 :
    m7a_18abb_odBoxOk 7
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_45 :
    m7a_18abb_odBoxOk 7
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_46 :
    m7a_18abb_odBoxOk 7
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_47 :
    m7a_18abb_odBoxOk 7
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_48 :
    m7a_18abb_odBoxOk 7
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_49 :
    m7a_18abb_odBoxOk 7
      ⟨211, 215, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_50 :
    m7a_18abb_odBoxOk 7
      ⟨215, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_51 :
    m7a_18abb_odBoxOk 7
      ⟨219, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_52 :
    m7a_18abb_odBoxOk 7
      ⟨223, 231, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_53 :
    m7a_18abb_odBoxOk 7
      ⟨231, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_54 :
    m7a_18abb_odBoxOk 7
      ⟨239, 247, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_55 :
    m7a_18abb_odBoxOk 7
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_56 :
    m7a_18abb_odBoxOk 7
      ⟨255, 263, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_57 :
    m7a_18abb_odBoxOk 7
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_58 :
    m7a_18abb_odBoxOk 7
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_59 :
    m7a_18abb_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_60 :
    m7a_18abb_odBoxOk 7
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_61 :
    m7a_18abb_odBoxOk 7
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_62 :
    m7a_18abb_odBoxOk 7
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_63 :
    m7a_18abb_odBoxOk 7
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_64 :
    m7a_18abb_odBoxOk 7
      ⟨319, 335, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_65 :
    m7a_18abb_odBoxOk 7
      ⟨335, 351, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_66 :
    m7a_18abb_odBoxOk 7
      ⟨351, 367, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_67 :
    m7a_18abb_odBoxOk 7
      ⟨367, 383, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_68 :
    m7a_18abb_odBoxOk 7
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_69 :
    m7a_18abb_odBoxOk 7
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_70 :
    m7a_18abb_odBoxOk 7
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_71 :
    m7a_18abb_odBoxOk 7
      ⟨431, 447, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_72 :
    m7a_18abb_odBoxOk 7
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_73 :
    m7a_18abb_odBoxOk 7
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_74 :
    m7a_18abb_odBoxOk 7
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_75 :
    m7a_18abb_odBoxOk 7
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_76 :
    m7a_18abb_odBoxOk 7
      ⟨511, 543, 16, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_77 :
    m7a_18abb_odBoxOk 7
      ⟨543, 575, 16, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_78 :
    m7a_18abb_odBoxOk 7
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_79 :
    m7a_18abb_odBoxOk 7
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_80 :
    m7a_18abb_odBoxOk 7
      ⟨639, 671, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_81 :
    m7a_18abb_odBoxOk 7
      ⟨671, 703, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_82 :
    m7a_18abb_odBoxOk 7
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_83 :
    m7a_18abb_odBoxOk 7
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18abb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 7
      48 1
      287 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 7
      48 1
      8 1 (m7a_18abb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_59 <|
  hr
private theorem m7a_18abb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 7
      48 1
      287 16 m7a_18abb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18abb_od7_83 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_18abb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18abb_pPos m7a_18abb_pNeg m7a_18abb_pPosCol m7a_18abb_pNegCol
      2057 2060 4805 4810 4000 7
      48 1
      8 1 m7a_18abb_od7_boxes = true :=
  m7a_18abb_od7_ok_s0 <|
  m7a_18abb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
