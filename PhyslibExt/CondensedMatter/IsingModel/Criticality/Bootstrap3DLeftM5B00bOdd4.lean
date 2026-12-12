/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B00bCore

/-!
# Mixed Odd Chunk 4 for `[0.509,0.5105]x[1.2425,1.245]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m5b_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_00b_od4_0 :
    m5b_00b_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_1 :
    m5b_00b_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_2 :
    m5b_00b_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_3 :
    m5b_00b_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_4 :
    m5b_00b_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_5 :
    m5b_00b_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_6 :
    m5b_00b_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_7 :
    m5b_00b_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_8 :
    m5b_00b_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_9 :
    m5b_00b_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_10 :
    m5b_00b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_11 :
    m5b_00b_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_12 :
    m5b_00b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_13 :
    m5b_00b_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_14 :
    m5b_00b_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_15 :
    m5b_00b_odBoxOk 4
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_16 :
    m5b_00b_odBoxOk 4
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_17 :
    m5b_00b_odBoxOk 4
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_18 :
    m5b_00b_odBoxOk 4
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_19 :
    m5b_00b_odBoxOk 4
      ⟨197, 198, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_20 :
    m5b_00b_odBoxOk 4
      ⟨99, 100, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_21 :
    m5b_00b_odBoxOk 4
      ⟨100, 101, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_22 :
    m5b_00b_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_23 :
    m5b_00b_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_24 :
    m5b_00b_odBoxOk 4
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_25 :
    m5b_00b_odBoxOk 4
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_26 :
    m5b_00b_odBoxOk 4
      ⟨105, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_27 :
    m5b_00b_odBoxOk 4
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_28 :
    m5b_00b_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_29 :
    m5b_00b_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_30 :
    m5b_00b_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_31 :
    m5b_00b_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_32 :
    m5b_00b_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_33 :
    m5b_00b_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_34 :
    m5b_00b_odBoxOk 4
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_35 :
    m5b_00b_odBoxOk 4
      ⟨123, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_36 :
    m5b_00b_odBoxOk 4
      ⟨125, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_37 :
    m5b_00b_odBoxOk 4
      ⟨127, 129, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_38 :
    m5b_00b_odBoxOk 4
      ⟨129, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_39 :
    m5b_00b_odBoxOk 4
      ⟨133, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_40 :
    m5b_00b_odBoxOk 4
      ⟨137, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_41 :
    m5b_00b_odBoxOk 4
      ⟨141, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_42 :
    m5b_00b_odBoxOk 4
      ⟨145, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_43 :
    m5b_00b_odBoxOk 4
      ⟨149, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_44 :
    m5b_00b_odBoxOk 4
      ⟨153, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_45 :
    m5b_00b_odBoxOk 4
      ⟨157, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_46 :
    m5b_00b_odBoxOk 4
      ⟨161, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_47 :
    m5b_00b_odBoxOk 4
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_48 :
    m5b_00b_odBoxOk 4
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_49 :
    m5b_00b_odBoxOk 4
      ⟨173, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_50 :
    m5b_00b_odBoxOk 4
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_51 :
    m5b_00b_odBoxOk 4
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_52 :
    m5b_00b_odBoxOk 4
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_53 :
    m5b_00b_odBoxOk 4
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_54 :
    m5b_00b_odBoxOk 4
      ⟨193, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_55 :
    m5b_00b_odBoxOk 4
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_56 :
    m5b_00b_odBoxOk 4
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_57 :
    m5b_00b_odBoxOk 4
      ⟨205, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_58 :
    m5b_00b_odBoxOk 4
      ⟨209, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_59 :
    m5b_00b_odBoxOk 4
      ⟨213, 221, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_60 :
    m5b_00b_odBoxOk 4
      ⟨221, 229, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_61 :
    m5b_00b_odBoxOk 4
      ⟨229, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_62 :
    m5b_00b_odBoxOk 4
      ⟨237, 245, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_63 :
    m5b_00b_odBoxOk 4
      ⟨245, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_64 :
    m5b_00b_odBoxOk 4
      ⟨253, 261, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_65 :
    m5b_00b_odBoxOk 4
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_66 :
    m5b_00b_odBoxOk 4
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_67 :
    m5b_00b_odBoxOk 4
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_68 :
    m5b_00b_odBoxOk 4
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_69 :
    m5b_00b_odBoxOk 4
      ⟨293, 309, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_70 :
    m5b_00b_odBoxOk 4
      ⟨309, 325, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_71 :
    m5b_00b_odBoxOk 4
      ⟨325, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_72 :
    m5b_00b_odBoxOk 4
      ⟨341, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_73 :
    m5b_00b_odBoxOk 4
      ⟨357, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_74 :
    m5b_00b_odBoxOk 4
      ⟨373, 389, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_75 :
    m5b_00b_odBoxOk 4
      ⟨389, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_76 :
    m5b_00b_odBoxOk 4
      ⟨405, 421, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_77 :
    m5b_00b_odBoxOk 4
      ⟨421, 437, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_78 :
    m5b_00b_odBoxOk 4
      ⟨437, 469, 16, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_79 :
    m5b_00b_odBoxOk 4
      ⟨469, 501, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_80 :
    m5b_00b_odBoxOk 4
      ⟨501, 533, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_81 :
    m5b_00b_odBoxOk 4
      ⟨533, 565, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_82 :
    m5b_00b_odBoxOk 4
      ⟨565, 597, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_83 :
    m5b_00b_odBoxOk 4
      ⟨597, 629, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_84 :
    m5b_00b_odBoxOk 4
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_85 :
    m5b_00b_odBoxOk 4
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_86 :
    m5b_00b_odBoxOk 4
      ⟨693, 725, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_87 :
    m5b_00b_odBoxOk 4
      ⟨725, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00b_pPos m5b_00b_pNeg m5b_00b_pPosCol m5b_00b_pNegCol
      1018 1021 2485 2490 2000 4
      48 1
      221 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00b_pPos m5b_00b_pNeg m5b_00b_pPosCol m5b_00b_pNegCol
      1018 1021 2485 2490 2000 4
      48 1
      5 1 (m5b_00b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_59 <|
  hr
private theorem m5b_00b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00b_pPos m5b_00b_pNeg m5b_00b_pPosCol m5b_00b_pNegCol
      1018 1021 2485 2490 2000 4
      48 1
      221 16 m5b_00b_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00b_od4_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_00b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00b_pPos m5b_00b_pNeg m5b_00b_pPosCol m5b_00b_pNegCol
      1018 1021 2485 2490 2000 4
      48 1
      5 1 m5b_00b_od4_boxes = true :=
  m5b_00b_od4_ok_s0 <|
  m5b_00b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
