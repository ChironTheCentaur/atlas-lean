/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A35abbCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.28625,1.2875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_35abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_35abb_od4_0 :
    m7a_35abb_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_1 :
    m7a_35abb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_2 :
    m7a_35abb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_3 :
    m7a_35abb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_4 :
    m7a_35abb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_5 :
    m7a_35abb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_6 :
    m7a_35abb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_7 :
    m7a_35abb_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_8 :
    m7a_35abb_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_9 :
    m7a_35abb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_10 :
    m7a_35abb_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_11 :
    m7a_35abb_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_12 :
    m7a_35abb_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_13 :
    m7a_35abb_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_14 :
    m7a_35abb_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_15 :
    m7a_35abb_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_16 :
    m7a_35abb_odBoxOk 4
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_17 :
    m7a_35abb_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_18 :
    m7a_35abb_odBoxOk 4
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_19 :
    m7a_35abb_odBoxOk 4
      ⟨380, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_20 :
    m7a_35abb_odBoxOk 4
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_21 :
    m7a_35abb_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_22 :
    m7a_35abb_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_23 :
    m7a_35abb_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_24 :
    m7a_35abb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_25 :
    m7a_35abb_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_26 :
    m7a_35abb_odBoxOk 4
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_27 :
    m7a_35abb_odBoxOk 4
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_28 :
    m7a_35abb_odBoxOk 4
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_29 :
    m7a_35abb_odBoxOk 4
      ⟨197, 198, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_30 :
    m7a_35abb_odBoxOk 4
      ⟨99, 100, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_31 :
    m7a_35abb_odBoxOk 4
      ⟨100, 101, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_32 :
    m7a_35abb_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_33 :
    m7a_35abb_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_34 :
    m7a_35abb_odBoxOk 4
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_35 :
    m7a_35abb_odBoxOk 4
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_36 :
    m7a_35abb_odBoxOk 4
      ⟨105, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_37 :
    m7a_35abb_odBoxOk 4
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_38 :
    m7a_35abb_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_39 :
    m7a_35abb_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_40 :
    m7a_35abb_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_41 :
    m7a_35abb_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_42 :
    m7a_35abb_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_43 :
    m7a_35abb_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_44 :
    m7a_35abb_odBoxOk 4
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_45 :
    m7a_35abb_odBoxOk 4
      ⟨123, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_46 :
    m7a_35abb_odBoxOk 4
      ⟨127, 131, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_47 :
    m7a_35abb_odBoxOk 4
      ⟨131, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_48 :
    m7a_35abb_odBoxOk 4
      ⟨135, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_49 :
    m7a_35abb_odBoxOk 4
      ⟨139, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_50 :
    m7a_35abb_odBoxOk 4
      ⟨143, 147, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_51 :
    m7a_35abb_odBoxOk 4
      ⟨147, 151, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_52 :
    m7a_35abb_odBoxOk 4
      ⟨151, 155, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_53 :
    m7a_35abb_odBoxOk 4
      ⟨155, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_54 :
    m7a_35abb_odBoxOk 4
      ⟨159, 163, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_55 :
    m7a_35abb_odBoxOk 4
      ⟨163, 167, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_56 :
    m7a_35abb_odBoxOk 4
      ⟨167, 171, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_57 :
    m7a_35abb_odBoxOk 4
      ⟨171, 175, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_58 :
    m7a_35abb_odBoxOk 4
      ⟨175, 179, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_59 :
    m7a_35abb_odBoxOk 4
      ⟨179, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_60 :
    m7a_35abb_odBoxOk 4
      ⟨187, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_61 :
    m7a_35abb_odBoxOk 4
      ⟨195, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_62 :
    m7a_35abb_odBoxOk 4
      ⟨203, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_63 :
    m7a_35abb_odBoxOk 4
      ⟨211, 219, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_64 :
    m7a_35abb_odBoxOk 4
      ⟨219, 227, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_65 :
    m7a_35abb_odBoxOk 4
      ⟨227, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_66 :
    m7a_35abb_odBoxOk 4
      ⟨235, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_67 :
    m7a_35abb_odBoxOk 4
      ⟨243, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_68 :
    m7a_35abb_odBoxOk 4
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_69 :
    m7a_35abb_odBoxOk 4
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_70 :
    m7a_35abb_odBoxOk 4
      ⟨267, 275, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_71 :
    m7a_35abb_odBoxOk 4
      ⟨275, 291, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_72 :
    m7a_35abb_odBoxOk 4
      ⟨291, 307, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_73 :
    m7a_35abb_odBoxOk 4
      ⟨307, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_74 :
    m7a_35abb_odBoxOk 4
      ⟨323, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_75 :
    m7a_35abb_odBoxOk 4
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_76 :
    m7a_35abb_odBoxOk 4
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_77 :
    m7a_35abb_odBoxOk 4
      ⟨371, 387, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_78 :
    m7a_35abb_odBoxOk 4
      ⟨387, 403, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_79 :
    m7a_35abb_odBoxOk 4
      ⟨403, 419, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_80 :
    m7a_35abb_odBoxOk 4
      ⟨419, 435, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_81 :
    m7a_35abb_odBoxOk 4
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_82 :
    m7a_35abb_odBoxOk 4
      ⟨451, 483, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_83 :
    m7a_35abb_odBoxOk 4
      ⟨483, 515, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_84 :
    m7a_35abb_odBoxOk 4
      ⟨515, 547, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_85 :
    m7a_35abb_odBoxOk 4
      ⟨547, 579, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_86 :
    m7a_35abb_odBoxOk 4
      ⟨579, 611, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_87 :
    m7a_35abb_odBoxOk 4
      ⟨611, 643, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_88 :
    m7a_35abb_odBoxOk 4
      ⟨643, 675, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_89 :
    m7a_35abb_odBoxOk 4
      ⟨675, 707, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_90 :
    m7a_35abb_odBoxOk 4
      ⟨1414, 1475, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_91 :
    m7a_35abb_odBoxOk 4
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35abb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 4
      48 1
      187 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 4
      48 1
      5 1 (m7a_35abb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_59 <|
  hr
private theorem m7a_35abb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 4
      48 1
      187 16 m7a_35abb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35abb_od4_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_35abb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35abb_pPos m7a_35abb_pNeg m7a_35abb_pPosCol m7a_35abb_pNegCol
      2057 2060 5145 5150 4000 4
      48 1
      5 1 m7a_35abb_od4_boxes = true :=
  m7a_35abb_od4_ok_s0 <|
  m7a_35abb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
