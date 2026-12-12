/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B00aCore

/-!
# Mixed Odd Chunk 4 for `[0.509,0.5105]x[1.24,1.2425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m5b_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_00a_od4_0 :
    m5b_00a_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_1 :
    m5b_00a_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_2 :
    m5b_00a_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_3 :
    m5b_00a_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_4 :
    m5b_00a_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_5 :
    m5b_00a_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_6 :
    m5b_00a_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_7 :
    m5b_00a_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_8 :
    m5b_00a_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_9 :
    m5b_00a_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_10 :
    m5b_00a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_11 :
    m5b_00a_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_12 :
    m5b_00a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_13 :
    m5b_00a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_14 :
    m5b_00a_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_15 :
    m5b_00a_odBoxOk 4
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_16 :
    m5b_00a_odBoxOk 4
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_17 :
    m5b_00a_odBoxOk 4
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_18 :
    m5b_00a_odBoxOk 4
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_19 :
    m5b_00a_odBoxOk 4
      ⟨197, 198, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_20 :
    m5b_00a_odBoxOk 4
      ⟨99, 100, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_21 :
    m5b_00a_odBoxOk 4
      ⟨100, 101, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_22 :
    m5b_00a_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_23 :
    m5b_00a_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_24 :
    m5b_00a_odBoxOk 4
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_25 :
    m5b_00a_odBoxOk 4
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_26 :
    m5b_00a_odBoxOk 4
      ⟨105, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_27 :
    m5b_00a_odBoxOk 4
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_28 :
    m5b_00a_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_29 :
    m5b_00a_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_30 :
    m5b_00a_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_31 :
    m5b_00a_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_32 :
    m5b_00a_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_33 :
    m5b_00a_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_34 :
    m5b_00a_odBoxOk 4
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_35 :
    m5b_00a_odBoxOk 4
      ⟨123, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_36 :
    m5b_00a_odBoxOk 4
      ⟨125, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_37 :
    m5b_00a_odBoxOk 4
      ⟨127, 131, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_38 :
    m5b_00a_odBoxOk 4
      ⟨131, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_39 :
    m5b_00a_odBoxOk 4
      ⟨135, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_40 :
    m5b_00a_odBoxOk 4
      ⟨139, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_41 :
    m5b_00a_odBoxOk 4
      ⟨143, 147, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_42 :
    m5b_00a_odBoxOk 4
      ⟨147, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_43 :
    m5b_00a_odBoxOk 4
      ⟨151, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_44 :
    m5b_00a_odBoxOk 4
      ⟨155, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_45 :
    m5b_00a_odBoxOk 4
      ⟨159, 163, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_46 :
    m5b_00a_odBoxOk 4
      ⟨163, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_47 :
    m5b_00a_odBoxOk 4
      ⟨167, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_48 :
    m5b_00a_odBoxOk 4
      ⟨171, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_49 :
    m5b_00a_odBoxOk 4
      ⟨175, 179, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_50 :
    m5b_00a_odBoxOk 4
      ⟨179, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_51 :
    m5b_00a_odBoxOk 4
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_52 :
    m5b_00a_odBoxOk 4
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_53 :
    m5b_00a_odBoxOk 4
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_54 :
    m5b_00a_odBoxOk 4
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_55 :
    m5b_00a_odBoxOk 4
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_56 :
    m5b_00a_odBoxOk 4
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_57 :
    m5b_00a_odBoxOk 4
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_58 :
    m5b_00a_odBoxOk 4
      ⟨211, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_59 :
    m5b_00a_odBoxOk 4
      ⟨215, 223, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_60 :
    m5b_00a_odBoxOk 4
      ⟨223, 231, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_61 :
    m5b_00a_odBoxOk 4
      ⟨231, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_62 :
    m5b_00a_odBoxOk 4
      ⟨239, 247, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_63 :
    m5b_00a_odBoxOk 4
      ⟨247, 255, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_64 :
    m5b_00a_odBoxOk 4
      ⟨255, 263, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_65 :
    m5b_00a_odBoxOk 4
      ⟨263, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_66 :
    m5b_00a_odBoxOk 4
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_67 :
    m5b_00a_odBoxOk 4
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_68 :
    m5b_00a_odBoxOk 4
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_69 :
    m5b_00a_odBoxOk 4
      ⟨295, 311, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_70 :
    m5b_00a_odBoxOk 4
      ⟨311, 327, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_71 :
    m5b_00a_odBoxOk 4
      ⟨327, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_72 :
    m5b_00a_odBoxOk 4
      ⟨343, 359, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_73 :
    m5b_00a_odBoxOk 4
      ⟨359, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_74 :
    m5b_00a_odBoxOk 4
      ⟨375, 391, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_75 :
    m5b_00a_odBoxOk 4
      ⟨391, 407, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_76 :
    m5b_00a_odBoxOk 4
      ⟨407, 423, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_77 :
    m5b_00a_odBoxOk 4
      ⟨423, 439, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_78 :
    m5b_00a_odBoxOk 4
      ⟨439, 471, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_79 :
    m5b_00a_odBoxOk 4
      ⟨471, 503, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_80 :
    m5b_00a_odBoxOk 4
      ⟨503, 535, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_81 :
    m5b_00a_odBoxOk 4
      ⟨535, 567, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_82 :
    m5b_00a_odBoxOk 4
      ⟨567, 599, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_83 :
    m5b_00a_odBoxOk 4
      ⟨599, 631, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_84 :
    m5b_00a_odBoxOk 4
      ⟨631, 663, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_85 :
    m5b_00a_odBoxOk 4
      ⟨663, 695, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_86 :
    m5b_00a_odBoxOk 4
      ⟨695, 727, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_87 :
    m5b_00a_odBoxOk 4
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_00a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 4
      48 1
      223 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 4
      48 1
      5 1 (m5b_00a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_59 <|
  hr
private theorem m5b_00a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 4
      48 1
      223 16 m5b_00a_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_00a_od4_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_00a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_00a_pPos m5b_00a_pNeg m5b_00a_pPosCol m5b_00a_pNegCol
      1018 1021 2480 2485 2000 4
      48 1
      5 1 m5b_00a_od4_boxes = true :=
  m5b_00a_od4_ok_s0 <|
  m5b_00a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
