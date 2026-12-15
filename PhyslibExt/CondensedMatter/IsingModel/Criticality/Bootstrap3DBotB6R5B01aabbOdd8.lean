/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5B01aabbCore

/-!
# Mixed Odd Chunk 8 for `[0.517744,0.517787]x[1.3997,1.3998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r5b_01aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5b_01aabb_od8_0 :
    b6r5b_01aabb_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_1 :
    b6r5b_01aabb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_2 :
    b6r5b_01aabb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_3 :
    b6r5b_01aabb_odBoxOk 8
      ⟨75, 76, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_4 :
    b6r5b_01aabb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_5 :
    b6r5b_01aabb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_6 :
    b6r5b_01aabb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_7 :
    b6r5b_01aabb_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_8 :
    b6r5b_01aabb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_9 :
    b6r5b_01aabb_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_10 :
    b6r5b_01aabb_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_11 :
    b6r5b_01aabb_odBoxOk 8
      ⟨159, 160, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_12 :
    b6r5b_01aabb_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_13 :
    b6r5b_01aabb_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_14 :
    b6r5b_01aabb_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_15 :
    b6r5b_01aabb_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_16 :
    b6r5b_01aabb_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_17 :
    b6r5b_01aabb_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_18 :
    b6r5b_01aabb_odBoxOk 8
      ⟨326, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_19 :
    b6r5b_01aabb_odBoxOk 8
      ⟨327, 328, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_20 :
    b6r5b_01aabb_odBoxOk 8
      ⟨328, 329, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_21 :
    b6r5b_01aabb_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_22 :
    b6r5b_01aabb_odBoxOk 8
      ⟨330, 331, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_23 :
    b6r5b_01aabb_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_24 :
    b6r5b_01aabb_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_25 :
    b6r5b_01aabb_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_26 :
    b6r5b_01aabb_odBoxOk 8
      ⟨167, 168, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_27 :
    b6r5b_01aabb_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_28 :
    b6r5b_01aabb_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_29 :
    b6r5b_01aabb_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_30 :
    b6r5b_01aabb_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_31 :
    b6r5b_01aabb_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_32 :
    b6r5b_01aabb_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_33 :
    b6r5b_01aabb_odBoxOk 8
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_34 :
    b6r5b_01aabb_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_35 :
    b6r5b_01aabb_odBoxOk 8
      ⟨88, 89, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_36 :
    b6r5b_01aabb_odBoxOk 8
      ⟨89, 90, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_37 :
    b6r5b_01aabb_odBoxOk 8
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_38 :
    b6r5b_01aabb_odBoxOk 8
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_39 :
    b6r5b_01aabb_odBoxOk 8
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_40 :
    b6r5b_01aabb_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_41 :
    b6r5b_01aabb_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_42 :
    b6r5b_01aabb_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_43 :
    b6r5b_01aabb_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_44 :
    b6r5b_01aabb_odBoxOk 8
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_45 :
    b6r5b_01aabb_odBoxOk 8
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_46 :
    b6r5b_01aabb_odBoxOk 8
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_47 :
    b6r5b_01aabb_odBoxOk 8
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_48 :
    b6r5b_01aabb_odBoxOk 8
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_49 :
    b6r5b_01aabb_odBoxOk 8
      ⟨102, 103, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_50 :
    b6r5b_01aabb_odBoxOk 8
      ⟨103, 105, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_51 :
    b6r5b_01aabb_odBoxOk 8
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_52 :
    b6r5b_01aabb_odBoxOk 8
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_53 :
    b6r5b_01aabb_odBoxOk 8
      ⟨109, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_54 :
    b6r5b_01aabb_odBoxOk 8
      ⟨111, 113, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_55 :
    b6r5b_01aabb_odBoxOk 8
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_56 :
    b6r5b_01aabb_odBoxOk 8
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_57 :
    b6r5b_01aabb_odBoxOk 8
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_58 :
    b6r5b_01aabb_odBoxOk 8
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_59 :
    b6r5b_01aabb_odBoxOk 8
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_60 :
    b6r5b_01aabb_odBoxOk 8
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_61 :
    b6r5b_01aabb_odBoxOk 8
      ⟨125, 129, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_62 :
    b6r5b_01aabb_odBoxOk 8
      ⟨129, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_63 :
    b6r5b_01aabb_odBoxOk 8
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_64 :
    b6r5b_01aabb_odBoxOk 8
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_65 :
    b6r5b_01aabb_odBoxOk 8
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_66 :
    b6r5b_01aabb_odBoxOk 8
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_67 :
    b6r5b_01aabb_odBoxOk 8
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_68 :
    b6r5b_01aabb_odBoxOk 8
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_69 :
    b6r5b_01aabb_odBoxOk 8
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_70 :
    b6r5b_01aabb_odBoxOk 8
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_71 :
    b6r5b_01aabb_odBoxOk 8
      ⟨165, 169, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_72 :
    b6r5b_01aabb_odBoxOk 8
      ⟨169, 177, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_73 :
    b6r5b_01aabb_odBoxOk 8
      ⟨177, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_74 :
    b6r5b_01aabb_odBoxOk 8
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_75 :
    b6r5b_01aabb_odBoxOk 8
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_76 :
    b6r5b_01aabb_odBoxOk 8
      ⟨201, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_77 :
    b6r5b_01aabb_odBoxOk 8
      ⟨209, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_78 :
    b6r5b_01aabb_odBoxOk 8
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_79 :
    b6r5b_01aabb_odBoxOk 8
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_80 :
    b6r5b_01aabb_odBoxOk 8
      ⟨233, 241, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_81 :
    b6r5b_01aabb_odBoxOk 8
      ⟨241, 249, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_82 :
    b6r5b_01aabb_odBoxOk 8
      ⟨249, 257, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_83 :
    b6r5b_01aabb_odBoxOk 8
      ⟨257, 265, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_84 :
    b6r5b_01aabb_odBoxOk 8
      ⟨265, 281, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_85 :
    b6r5b_01aabb_odBoxOk 8
      ⟨281, 297, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_86 :
    b6r5b_01aabb_odBoxOk 8
      ⟨297, 313, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_87 :
    b6r5b_01aabb_odBoxOk 8
      ⟨313, 329, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_88 :
    b6r5b_01aabb_odBoxOk 8
      ⟨329, 345, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_89 :
    b6r5b_01aabb_odBoxOk 8
      ⟨345, 361, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_90 :
    b6r5b_01aabb_odBoxOk 8
      ⟨361, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5b_01aabb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aabb_pPos b6r5b_01aabb_pNeg b6r5b_01aabb_pPosCol b6r5b_01aabb_pNegCol
      82839 82846 223952 223968 160000 8
      48 1
      123 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aabb_pPos b6r5b_01aabb_pNeg b6r5b_01aabb_pPosCol b6r5b_01aabb_pNegCol
      82839 82846 223952 223968 160000 8
      48 1
      9 1 (b6r5b_01aabb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_59 <|
  hr
private theorem b6r5b_01aabb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aabb_pPos b6r5b_01aabb_pNeg b6r5b_01aabb_pPosCol b6r5b_01aabb_pNegCol
      82839 82846 223952 223968 160000 8
      48 1
      123 8 b6r5b_01aabb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5b_01aabb_od8_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5b_01aabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5b_01aabb_pPos b6r5b_01aabb_pNeg b6r5b_01aabb_pPosCol b6r5b_01aabb_pNegCol
      82839 82846 223952 223968 160000 8
      48 1
      9 1 b6r5b_01aabb_od8_boxes = true :=
  b6r5b_01aabb_od8_ok_s0 <|
  b6r5b_01aabb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
