/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.400125,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t09_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbabb_od9_0 :
    m9t09_04bbabb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_1 :
    m9t09_04bbabb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_2 :
    m9t09_04bbabb_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_3 :
    m9t09_04bbabb_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_4 :
    m9t09_04bbabb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_5 :
    m9t09_04bbabb_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_6 :
    m9t09_04bbabb_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_7 :
    m9t09_04bbabb_odBoxOk 9
      ⟨334, 335, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_8 :
    m9t09_04bbabb_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_9 :
    m9t09_04bbabb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_10 :
    m9t09_04bbabb_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_11 :
    m9t09_04bbabb_odBoxOk 9
      ⟨676, 677, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_12 :
    m9t09_04bbabb_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_13 :
    m9t09_04bbabb_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_14 :
    m9t09_04bbabb_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_15 :
    m9t09_04bbabb_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_16 :
    m9t09_04bbabb_odBoxOk 9
      ⟨681, 682, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_17 :
    m9t09_04bbabb_odBoxOk 9
      ⟨682, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_18 :
    m9t09_04bbabb_odBoxOk 9
      ⟨683, 684, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_19 :
    m9t09_04bbabb_odBoxOk 9
      ⟨684, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_20 :
    m9t09_04bbabb_odBoxOk 9
      ⟨685, 686, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_21 :
    m9t09_04bbabb_odBoxOk 9
      ⟨343, 344, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_22 :
    m9t09_04bbabb_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_23 :
    m9t09_04bbabb_odBoxOk 9
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_24 :
    m9t09_04bbabb_odBoxOk 9
      ⟨346, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_25 :
    m9t09_04bbabb_odBoxOk 9
      ⟨347, 348, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_26 :
    m9t09_04bbabb_odBoxOk 9
      ⟨174, 175, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_27 :
    m9t09_04bbabb_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_28 :
    m9t09_04bbabb_odBoxOk 9
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_29 :
    m9t09_04bbabb_odBoxOk 9
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_30 :
    m9t09_04bbabb_odBoxOk 9
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_31 :
    m9t09_04bbabb_odBoxOk 9
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_32 :
    m9t09_04bbabb_odBoxOk 9
      ⟨90, 91, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_33 :
    m9t09_04bbabb_odBoxOk 9
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_34 :
    m9t09_04bbabb_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_35 :
    m9t09_04bbabb_odBoxOk 9
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_36 :
    m9t09_04bbabb_odBoxOk 9
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_37 :
    m9t09_04bbabb_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_38 :
    m9t09_04bbabb_odBoxOk 9
      ⟨96, 97, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_39 :
    m9t09_04bbabb_odBoxOk 9
      ⟨97, 98, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_40 :
    m9t09_04bbabb_odBoxOk 9
      ⟨98, 99, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_41 :
    m9t09_04bbabb_odBoxOk 9
      ⟨99, 101, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_42 :
    m9t09_04bbabb_odBoxOk 9
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_43 :
    m9t09_04bbabb_odBoxOk 9
      ⟨103, 105, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_44 :
    m9t09_04bbabb_odBoxOk 9
      ⟨105, 107, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_45 :
    m9t09_04bbabb_odBoxOk 9
      ⟨107, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_46 :
    m9t09_04bbabb_odBoxOk 9
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_47 :
    m9t09_04bbabb_odBoxOk 9
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_48 :
    m9t09_04bbabb_odBoxOk 9
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_49 :
    m9t09_04bbabb_odBoxOk 9
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_50 :
    m9t09_04bbabb_odBoxOk 9
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_51 :
    m9t09_04bbabb_odBoxOk 9
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_52 :
    m9t09_04bbabb_odBoxOk 9
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_53 :
    m9t09_04bbabb_odBoxOk 9
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_54 :
    m9t09_04bbabb_odBoxOk 9
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_55 :
    m9t09_04bbabb_odBoxOk 9
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_56 :
    m9t09_04bbabb_odBoxOk 9
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_57 :
    m9t09_04bbabb_odBoxOk 9
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_58 :
    m9t09_04bbabb_odBoxOk 9
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_59 :
    m9t09_04bbabb_odBoxOk 9
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_60 :
    m9t09_04bbabb_odBoxOk 9
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_61 :
    m9t09_04bbabb_odBoxOk 9
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_62 :
    m9t09_04bbabb_odBoxOk 9
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_63 :
    m9t09_04bbabb_odBoxOk 9
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_64 :
    m9t09_04bbabb_odBoxOk 9
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_65 :
    m9t09_04bbabb_odBoxOk 9
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_66 :
    m9t09_04bbabb_odBoxOk 9
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_67 :
    m9t09_04bbabb_odBoxOk 9
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_68 :
    m9t09_04bbabb_odBoxOk 9
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_69 :
    m9t09_04bbabb_odBoxOk 9
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_70 :
    m9t09_04bbabb_odBoxOk 9
      ⟨185, 189, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_71 :
    m9t09_04bbabb_odBoxOk 9
      ⟨189, 193, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_72 :
    m9t09_04bbabb_odBoxOk 9
      ⟨193, 201, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_73 :
    m9t09_04bbabb_odBoxOk 9
      ⟨201, 209, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_74 :
    m9t09_04bbabb_odBoxOk 9
      ⟨209, 217, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_75 :
    m9t09_04bbabb_odBoxOk 9
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_76 :
    m9t09_04bbabb_odBoxOk 9
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_77 :
    m9t09_04bbabb_odBoxOk 9
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_78 :
    m9t09_04bbabb_odBoxOk 9
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_79 :
    m9t09_04bbabb_odBoxOk 9
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_80 :
    m9t09_04bbabb_odBoxOk 9
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_81 :
    m9t09_04bbabb_odBoxOk 9
      ⟨265, 273, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_82 :
    m9t09_04bbabb_odBoxOk 9
      ⟨273, 281, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_83 :
    m9t09_04bbabb_odBoxOk 9
      ⟨281, 289, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_84 :
    m9t09_04bbabb_odBoxOk 9
      ⟨289, 297, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_85 :
    m9t09_04bbabb_odBoxOk 9
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_86 :
    m9t09_04bbabb_odBoxOk 9
      ⟨305, 321, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_87 :
    m9t09_04bbabb_odBoxOk 9
      ⟨321, 337, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_88 :
    m9t09_04bbabb_odBoxOk 9
      ⟨337, 353, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_89 :
    m9t09_04bbabb_odBoxOk 9
      ⟨706, 737, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_90 :
    m9t09_04bbabb_odBoxOk 9
      ⟨737, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 9
      48 1
      145 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 9
      48 1
      10 1 (m9t09_04bbabb_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_59 <|
  hr
private theorem m9t09_04bbabb_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 9
      48 1
      145 8 m9t09_04bbabb_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od9_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbabb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 9
      48 1
      10 1 m9t09_04bbabb_od9_boxes = true :=
  m9t09_04bbabb_od9_ok_s0 <|
  m9t09_04bbabb_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
