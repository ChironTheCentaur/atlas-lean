/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B19baCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.517]x[1.2975,1.29875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8b_19ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_19ba_od8_0 :
    m8b_19ba_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_1 :
    m8b_19ba_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_2 :
    m8b_19ba_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_3 :
    m8b_19ba_odBoxOk 8
      ⟨75, 76, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_4 :
    m8b_19ba_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_5 :
    m8b_19ba_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_6 :
    m8b_19ba_odBoxOk 8
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_7 :
    m8b_19ba_odBoxOk 8
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_8 :
    m8b_19ba_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_9 :
    m8b_19ba_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_10 :
    m8b_19ba_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_11 :
    m8b_19ba_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_12 :
    m8b_19ba_odBoxOk 8
      ⟨319, 320, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_13 :
    m8b_19ba_odBoxOk 8
      ⟨320, 321, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_14 :
    m8b_19ba_odBoxOk 8
      ⟨321, 322, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_15 :
    m8b_19ba_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_16 :
    m8b_19ba_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_17 :
    m8b_19ba_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_18 :
    m8b_19ba_odBoxOk 8
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_19 :
    m8b_19ba_odBoxOk 8
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_20 :
    m8b_19ba_odBoxOk 8
      ⟨327, 328, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_21 :
    m8b_19ba_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_22 :
    m8b_19ba_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_23 :
    m8b_19ba_odBoxOk 8
      ⟨330, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_24 :
    m8b_19ba_odBoxOk 8
      ⟨331, 332, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_25 :
    m8b_19ba_odBoxOk 8
      ⟨332, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_26 :
    m8b_19ba_odBoxOk 8
      ⟨333, 334, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_27 :
    m8b_19ba_odBoxOk 8
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_28 :
    m8b_19ba_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_29 :
    m8b_19ba_odBoxOk 8
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_30 :
    m8b_19ba_odBoxOk 8
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_31 :
    m8b_19ba_odBoxOk 8
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_32 :
    m8b_19ba_odBoxOk 8
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_33 :
    m8b_19ba_odBoxOk 8
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_34 :
    m8b_19ba_odBoxOk 8
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_35 :
    m8b_19ba_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_36 :
    m8b_19ba_odBoxOk 8
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_37 :
    m8b_19ba_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_38 :
    m8b_19ba_odBoxOk 8
      ⟨89, 90, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_39 :
    m8b_19ba_odBoxOk 8
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_40 :
    m8b_19ba_odBoxOk 8
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_41 :
    m8b_19ba_odBoxOk 8
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_42 :
    m8b_19ba_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_43 :
    m8b_19ba_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_44 :
    m8b_19ba_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_45 :
    m8b_19ba_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_46 :
    m8b_19ba_odBoxOk 8
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_47 :
    m8b_19ba_odBoxOk 8
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_48 :
    m8b_19ba_odBoxOk 8
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_49 :
    m8b_19ba_odBoxOk 8
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_50 :
    m8b_19ba_odBoxOk 8
      ⟨101, 102, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_51 :
    m8b_19ba_odBoxOk 8
      ⟨102, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_52 :
    m8b_19ba_odBoxOk 8
      ⟨103, 104, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_53 :
    m8b_19ba_odBoxOk 8
      ⟨104, 105, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_54 :
    m8b_19ba_odBoxOk 8
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_55 :
    m8b_19ba_odBoxOk 8
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_56 :
    m8b_19ba_odBoxOk 8
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_57 :
    m8b_19ba_odBoxOk 8
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_58 :
    m8b_19ba_odBoxOk 8
      ⟨109, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_59 :
    m8b_19ba_odBoxOk 8
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_60 :
    m8b_19ba_odBoxOk 8
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_61 :
    m8b_19ba_odBoxOk 8
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_62 :
    m8b_19ba_odBoxOk 8
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_63 :
    m8b_19ba_odBoxOk 8
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_64 :
    m8b_19ba_odBoxOk 8
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_65 :
    m8b_19ba_odBoxOk 8
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_66 :
    m8b_19ba_odBoxOk 8
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_67 :
    m8b_19ba_odBoxOk 8
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_68 :
    m8b_19ba_odBoxOk 8
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_69 :
    m8b_19ba_odBoxOk 8
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_70 :
    m8b_19ba_odBoxOk 8
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_71 :
    m8b_19ba_odBoxOk 8
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_72 :
    m8b_19ba_odBoxOk 8
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_73 :
    m8b_19ba_odBoxOk 8
      ⟨139, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_74 :
    m8b_19ba_odBoxOk 8
      ⟨141, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_75 :
    m8b_19ba_odBoxOk 8
      ⟨143, 145, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_76 :
    m8b_19ba_odBoxOk 8
      ⟨145, 147, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_77 :
    m8b_19ba_odBoxOk 8
      ⟨147, 149, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_78 :
    m8b_19ba_odBoxOk 8
      ⟨149, 151, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_79 :
    m8b_19ba_odBoxOk 8
      ⟨151, 155, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_80 :
    m8b_19ba_odBoxOk 8
      ⟨155, 159, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_81 :
    m8b_19ba_odBoxOk 8
      ⟨159, 163, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_82 :
    m8b_19ba_odBoxOk 8
      ⟨163, 167, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_83 :
    m8b_19ba_odBoxOk 8
      ⟨167, 171, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_84 :
    m8b_19ba_odBoxOk 8
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_85 :
    m8b_19ba_odBoxOk 8
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_86 :
    m8b_19ba_odBoxOk 8
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_87 :
    m8b_19ba_odBoxOk 8
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_88 :
    m8b_19ba_odBoxOk 8
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_89 :
    m8b_19ba_odBoxOk 8
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_90 :
    m8b_19ba_odBoxOk 8
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_91 :
    m8b_19ba_odBoxOk 8
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_92 :
    m8b_19ba_odBoxOk 8
      ⟨203, 207, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_93 :
    m8b_19ba_odBoxOk 8
      ⟨207, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_94 :
    m8b_19ba_odBoxOk 8
      ⟨211, 219, 8, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_95 :
    m8b_19ba_odBoxOk 8
      ⟨219, 227, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_96 :
    m8b_19ba_odBoxOk 8
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_97 :
    m8b_19ba_odBoxOk 8
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_98 :
    m8b_19ba_odBoxOk 8
      ⟨243, 251, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_99 :
    m8b_19ba_odBoxOk 8
      ⟨251, 259, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_100 :
    m8b_19ba_odBoxOk 8
      ⟨259, 267, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_101 :
    m8b_19ba_odBoxOk 8
      ⟨267, 275, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_102 :
    m8b_19ba_odBoxOk 8
      ⟨275, 283, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_103 :
    m8b_19ba_odBoxOk 8
      ⟨283, 291, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_104 :
    m8b_19ba_odBoxOk 8
      ⟨291, 299, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_105 :
    m8b_19ba_odBoxOk 8
      ⟨299, 307, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_106 :
    m8b_19ba_odBoxOk 8
      ⟨307, 315, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_107 :
    m8b_19ba_odBoxOk 8
      ⟨315, 323, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_108 :
    m8b_19ba_odBoxOk 8
      ⟨323, 339, 8, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_109 :
    m8b_19ba_odBoxOk 8
      ⟨339, 355, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_110 :
    m8b_19ba_odBoxOk 8
      ⟨710, 739, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_111 :
    m8b_19ba_odBoxOk 8
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_19ba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 8
      48 1
      113 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 8
      48 1
      9 1 (m8b_19ba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_59 <|
  hr
private theorem m8b_19ba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 8
      48 1
      113 8 m8b_19ba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_19ba_od8_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_19ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_19ba_pPos m8b_19ba_pNeg m8b_19ba_pPosCol m8b_19ba_pNegCol
      2064 2068 5190 5195 4000 8
      48 1
      9 1 m8b_19ba_od8_boxes = true :=
  m8b_19ba_od8_ok_s0 <|
  m8b_19ba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
