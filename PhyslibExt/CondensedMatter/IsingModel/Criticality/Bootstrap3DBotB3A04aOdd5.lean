/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A04aCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5184]x[1.224,1.227]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3a_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_04a_od5_0 :
    b3a_04a_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_1 :
    b3a_04a_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_2 :
    b3a_04a_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_3 :
    b3a_04a_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_4 :
    b3a_04a_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_5 :
    b3a_04a_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_6 :
    b3a_04a_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_7 :
    b3a_04a_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_8 :
    b3a_04a_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_9 :
    b3a_04a_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_10 :
    b3a_04a_odBoxOk 5
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_11 :
    b3a_04a_odBoxOk 5
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_12 :
    b3a_04a_odBoxOk 5
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_13 :
    b3a_04a_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_14 :
    b3a_04a_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_15 :
    b3a_04a_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_16 :
    b3a_04a_odBoxOk 5
      ⟨107, 108, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_17 :
    b3a_04a_odBoxOk 5
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_18 :
    b3a_04a_odBoxOk 5
      ⟨109, 110, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_19 :
    b3a_04a_odBoxOk 5
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_20 :
    b3a_04a_odBoxOk 5
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_21 :
    b3a_04a_odBoxOk 5
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_22 :
    b3a_04a_odBoxOk 5
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_23 :
    b3a_04a_odBoxOk 5
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_24 :
    b3a_04a_odBoxOk 5
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_25 :
    b3a_04a_odBoxOk 5
      ⟨116, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_26 :
    b3a_04a_odBoxOk 5
      ⟨117, 118, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_27 :
    b3a_04a_odBoxOk 5
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_28 :
    b3a_04a_odBoxOk 5
      ⟨119, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_29 :
    b3a_04a_odBoxOk 5
      ⟨121, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_30 :
    b3a_04a_odBoxOk 5
      ⟨123, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_31 :
    b3a_04a_odBoxOk 5
      ⟨125, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_32 :
    b3a_04a_odBoxOk 5
      ⟨127, 129, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_33 :
    b3a_04a_odBoxOk 5
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_34 :
    b3a_04a_odBoxOk 5
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_35 :
    b3a_04a_odBoxOk 5
      ⟨133, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_36 :
    b3a_04a_odBoxOk 5
      ⟨135, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_37 :
    b3a_04a_odBoxOk 5
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_38 :
    b3a_04a_odBoxOk 5
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_39 :
    b3a_04a_odBoxOk 5
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_40 :
    b3a_04a_odBoxOk 5
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_41 :
    b3a_04a_odBoxOk 5
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_42 :
    b3a_04a_odBoxOk 5
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_43 :
    b3a_04a_odBoxOk 5
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_44 :
    b3a_04a_odBoxOk 5
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_45 :
    b3a_04a_odBoxOk 5
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_46 :
    b3a_04a_odBoxOk 5
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_47 :
    b3a_04a_odBoxOk 5
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_48 :
    b3a_04a_odBoxOk 5
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_49 :
    b3a_04a_odBoxOk 5
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_50 :
    b3a_04a_odBoxOk 5
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_51 :
    b3a_04a_odBoxOk 5
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_52 :
    b3a_04a_odBoxOk 5
      ⟨167, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_53 :
    b3a_04a_odBoxOk 5
      ⟨171, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_54 :
    b3a_04a_odBoxOk 5
      ⟨175, 179, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_55 :
    b3a_04a_odBoxOk 5
      ⟨179, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_56 :
    b3a_04a_odBoxOk 5
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_57 :
    b3a_04a_odBoxOk 5
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_58 :
    b3a_04a_odBoxOk 5
      ⟨191, 195, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_59 :
    b3a_04a_odBoxOk 5
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_60 :
    b3a_04a_odBoxOk 5
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_61 :
    b3a_04a_odBoxOk 5
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_62 :
    b3a_04a_odBoxOk 5
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_63 :
    b3a_04a_odBoxOk 5
      ⟨211, 219, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_64 :
    b3a_04a_odBoxOk 5
      ⟨219, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_65 :
    b3a_04a_odBoxOk 5
      ⟨227, 235, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_66 :
    b3a_04a_odBoxOk 5
      ⟨235, 243, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_67 :
    b3a_04a_odBoxOk 5
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_68 :
    b3a_04a_odBoxOk 5
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_69 :
    b3a_04a_odBoxOk 5
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_70 :
    b3a_04a_odBoxOk 5
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_71 :
    b3a_04a_odBoxOk 5
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_72 :
    b3a_04a_odBoxOk 5
      ⟨283, 291, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_73 :
    b3a_04a_odBoxOk 5
      ⟨291, 299, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_74 :
    b3a_04a_odBoxOk 5
      ⟨299, 315, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_75 :
    b3a_04a_odBoxOk 5
      ⟨315, 331, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_76 :
    b3a_04a_odBoxOk 5
      ⟨331, 347, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_77 :
    b3a_04a_odBoxOk 5
      ⟨347, 363, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_78 :
    b3a_04a_odBoxOk 5
      ⟨363, 379, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_79 :
    b3a_04a_odBoxOk 5
      ⟨379, 395, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_80 :
    b3a_04a_odBoxOk 5
      ⟨395, 411, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_81 :
    b3a_04a_odBoxOk 5
      ⟨411, 427, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_82 :
    b3a_04a_odBoxOk 5
      ⟨427, 443, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_83 :
    b3a_04a_odBoxOk 5
      ⟨443, 459, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_84 :
    b3a_04a_odBoxOk 5
      ⟨459, 475, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_85 :
    b3a_04a_odBoxOk 5
      ⟨475, 507, 16, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_86 :
    b3a_04a_odBoxOk 5
      ⟨507, 539, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_87 :
    b3a_04a_odBoxOk 5
      ⟨539, 571, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_88 :
    b3a_04a_odBoxOk 5
      ⟨571, 603, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_89 :
    b3a_04a_odBoxOk 5
      ⟨603, 635, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_90 :
    b3a_04a_odBoxOk 5
      ⟨635, 667, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_91 :
    b3a_04a_odBoxOk 5
      ⟨667, 699, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_92 :
    b3a_04a_odBoxOk 5
      ⟨699, 731, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_93 :
    b3a_04a_odBoxOk 5
      ⟨731, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_04a_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04a_pPos b3a_04a_pNeg b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 5
      48 1
      199 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04a_pPos b3a_04a_pNeg b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 5
      48 1
      6 1 (b3a_04a_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_59 <|
  hr
private theorem b3a_04a_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04a_pPos b3a_04a_pNeg b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 5
      48 1
      199 16 b3a_04a_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_04a_od5_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_04a_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_04a_pPos b3a_04a_pNeg b3a_04a_pPosCol b3a_04a_pNegCol
      2585 2592 6120 6135 5000 5
      48 1
      6 1 b3a_04a_od5_boxes = true :=
  b3a_04a_od5_ok_s0 <|
  b3a_04a_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
