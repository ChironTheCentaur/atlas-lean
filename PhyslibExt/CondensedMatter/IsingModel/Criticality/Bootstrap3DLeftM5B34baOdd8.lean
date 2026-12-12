/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34baCore

/-!
# Mixed Odd Chunk 8 for `[0.5105,0.51125]x[1.3225,1.325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m5b_34ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_34ba_od8_0 :
    m5b_34ba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_1 :
    m5b_34ba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_2 :
    m5b_34ba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_3 :
    m5b_34ba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_4 :
    m5b_34ba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_5 :
    m5b_34ba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_6 :
    m5b_34ba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_7 :
    m5b_34ba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_8 :
    m5b_34ba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_9 :
    m5b_34ba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_10 :
    m5b_34ba_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_11 :
    m5b_34ba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_12 :
    m5b_34ba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_13 :
    m5b_34ba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_14 :
    m5b_34ba_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_15 :
    m5b_34ba_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_16 :
    m5b_34ba_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_17 :
    m5b_34ba_odBoxOk 8
      ⟨324, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_18 :
    m5b_34ba_odBoxOk 8
      ⟨325, 326, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_19 :
    m5b_34ba_odBoxOk 8
      ⟨326, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_20 :
    m5b_34ba_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_21 :
    m5b_34ba_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_22 :
    m5b_34ba_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_23 :
    m5b_34ba_odBoxOk 8
      ⟨165, 166, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_24 :
    m5b_34ba_odBoxOk 8
      ⟨166, 167, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_25 :
    m5b_34ba_odBoxOk 8
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_26 :
    m5b_34ba_odBoxOk 8
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_27 :
    m5b_34ba_odBoxOk 8
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_28 :
    m5b_34ba_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_29 :
    m5b_34ba_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_30 :
    m5b_34ba_odBoxOk 8
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_31 :
    m5b_34ba_odBoxOk 8
      ⟨173, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_32 :
    m5b_34ba_odBoxOk 8
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_33 :
    m5b_34ba_odBoxOk 8
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_34 :
    m5b_34ba_odBoxOk 8
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_35 :
    m5b_34ba_odBoxOk 8
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_36 :
    m5b_34ba_odBoxOk 8
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_37 :
    m5b_34ba_odBoxOk 8
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_38 :
    m5b_34ba_odBoxOk 8
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_39 :
    m5b_34ba_odBoxOk 8
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_40 :
    m5b_34ba_odBoxOk 8
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_41 :
    m5b_34ba_odBoxOk 8
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_42 :
    m5b_34ba_odBoxOk 8
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_43 :
    m5b_34ba_odBoxOk 8
      ⟨197, 201, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_44 :
    m5b_34ba_odBoxOk 8
      ⟨201, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_45 :
    m5b_34ba_odBoxOk 8
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_46 :
    m5b_34ba_odBoxOk 8
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_47 :
    m5b_34ba_odBoxOk 8
      ⟨213, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_48 :
    m5b_34ba_odBoxOk 8
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_49 :
    m5b_34ba_odBoxOk 8
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_50 :
    m5b_34ba_odBoxOk 8
      ⟨225, 229, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_51 :
    m5b_34ba_odBoxOk 8
      ⟨229, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_52 :
    m5b_34ba_odBoxOk 8
      ⟨233, 237, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_53 :
    m5b_34ba_odBoxOk 8
      ⟨237, 241, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_54 :
    m5b_34ba_odBoxOk 8
      ⟨241, 245, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_55 :
    m5b_34ba_odBoxOk 8
      ⟨245, 253, 16, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_56 :
    m5b_34ba_odBoxOk 8
      ⟨253, 261, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_57 :
    m5b_34ba_odBoxOk 8
      ⟨261, 269, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_58 :
    m5b_34ba_odBoxOk 8
      ⟨269, 277, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_59 :
    m5b_34ba_odBoxOk 8
      ⟨277, 285, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_60 :
    m5b_34ba_odBoxOk 8
      ⟨285, 293, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_61 :
    m5b_34ba_odBoxOk 8
      ⟨293, 301, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_62 :
    m5b_34ba_odBoxOk 8
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_63 :
    m5b_34ba_odBoxOk 8
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_64 :
    m5b_34ba_odBoxOk 8
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_65 :
    m5b_34ba_odBoxOk 8
      ⟨325, 341, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_66 :
    m5b_34ba_odBoxOk 8
      ⟨341, 357, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_67 :
    m5b_34ba_odBoxOk 8
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_68 :
    m5b_34ba_odBoxOk 8
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_69 :
    m5b_34ba_odBoxOk 8
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_70 :
    m5b_34ba_odBoxOk 8
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_71 :
    m5b_34ba_odBoxOk 8
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_72 :
    m5b_34ba_odBoxOk 8
      ⟨437, 453, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_73 :
    m5b_34ba_odBoxOk 8
      ⟨453, 469, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_74 :
    m5b_34ba_odBoxOk 8
      ⟨469, 501, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_75 :
    m5b_34ba_odBoxOk 8
      ⟨501, 533, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_76 :
    m5b_34ba_odBoxOk 8
      ⟨533, 565, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_77 :
    m5b_34ba_odBoxOk 8
      ⟨565, 597, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_78 :
    m5b_34ba_odBoxOk 8
      ⟨597, 629, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_79 :
    m5b_34ba_odBoxOk 8
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_80 :
    m5b_34ba_odBoxOk 8
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_81 :
    m5b_34ba_odBoxOk 8
      ⟨693, 725, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_82 :
    m5b_34ba_odBoxOk 8
      ⟨725, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34ba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 8
      48 1
      285 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 8
      48 1
      9 1 (m5b_34ba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_59 <|
  hr
private theorem m5b_34ba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 8
      48 1
      285 16 m5b_34ba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34ba_od8_82 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_34ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34ba_pPos m5b_34ba_pNeg m5b_34ba_pPosCol m5b_34ba_pNegCol
      2042 2045 5290 5300 4000 8
      48 1
      9 1 m5b_34ba_od8_boxes = true :=
  m5b_34ba_od8_ok_s0 <|
  m5b_34ba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
