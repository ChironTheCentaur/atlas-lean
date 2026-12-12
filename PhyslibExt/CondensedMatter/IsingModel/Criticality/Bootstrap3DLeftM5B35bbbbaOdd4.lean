/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.511625,0.512]x[1.32875,1.329375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m5b_35bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbbba_od4_0 :
    m5b_35bbbba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_1 :
    m5b_35bbbba_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_2 :
    m5b_35bbbba_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_3 :
    m5b_35bbbba_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_4 :
    m5b_35bbbba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_5 :
    m5b_35bbbba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_6 :
    m5b_35bbbba_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_7 :
    m5b_35bbbba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_8 :
    m5b_35bbbba_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_9 :
    m5b_35bbbba_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_10 :
    m5b_35bbbba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_11 :
    m5b_35bbbba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_12 :
    m5b_35bbbba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_13 :
    m5b_35bbbba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_14 :
    m5b_35bbbba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_15 :
    m5b_35bbbba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_16 :
    m5b_35bbbba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_17 :
    m5b_35bbbba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_18 :
    m5b_35bbbba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_19 :
    m5b_35bbbba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_20 :
    m5b_35bbbba_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_21 :
    m5b_35bbbba_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_22 :
    m5b_35bbbba_odBoxOk 4
      ⟨196, 197, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_23 :
    m5b_35bbbba_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_24 :
    m5b_35bbbba_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_25 :
    m5b_35bbbba_odBoxOk 4
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_26 :
    m5b_35bbbba_odBoxOk 4
      ⟨100, 101, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_27 :
    m5b_35bbbba_odBoxOk 4
      ⟨101, 102, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_28 :
    m5b_35bbbba_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_29 :
    m5b_35bbbba_odBoxOk 4
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_30 :
    m5b_35bbbba_odBoxOk 4
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_31 :
    m5b_35bbbba_odBoxOk 4
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_32 :
    m5b_35bbbba_odBoxOk 4
      ⟨53, 54, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_33 :
    m5b_35bbbba_odBoxOk 4
      ⟨54, 55, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_34 :
    m5b_35bbbba_odBoxOk 4
      ⟨55, 56, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_35 :
    m5b_35bbbba_odBoxOk 4
      ⟨56, 57, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_36 :
    m5b_35bbbba_odBoxOk 4
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_37 :
    m5b_35bbbba_odBoxOk 4
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_38 :
    m5b_35bbbba_odBoxOk 4
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_39 :
    m5b_35bbbba_odBoxOk 4
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_40 :
    m5b_35bbbba_odBoxOk 4
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_41 :
    m5b_35bbbba_odBoxOk 4
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_42 :
    m5b_35bbbba_odBoxOk 4
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_43 :
    m5b_35bbbba_odBoxOk 4
      ⟨64, 65, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_44 :
    m5b_35bbbba_odBoxOk 4
      ⟨65, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_45 :
    m5b_35bbbba_odBoxOk 4
      ⟨67, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_46 :
    m5b_35bbbba_odBoxOk 4
      ⟨69, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_47 :
    m5b_35bbbba_odBoxOk 4
      ⟨71, 73, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_48 :
    m5b_35bbbba_odBoxOk 4
      ⟨73, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_49 :
    m5b_35bbbba_odBoxOk 4
      ⟨75, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_50 :
    m5b_35bbbba_odBoxOk 4
      ⟨77, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_51 :
    m5b_35bbbba_odBoxOk 4
      ⟨79, 81, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_52 :
    m5b_35bbbba_odBoxOk 4
      ⟨81, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_53 :
    m5b_35bbbba_odBoxOk 4
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_54 :
    m5b_35bbbba_odBoxOk 4
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_55 :
    m5b_35bbbba_odBoxOk 4
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_56 :
    m5b_35bbbba_odBoxOk 4
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_57 :
    m5b_35bbbba_odBoxOk 4
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_58 :
    m5b_35bbbba_odBoxOk 4
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_59 :
    m5b_35bbbba_odBoxOk 4
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_60 :
    m5b_35bbbba_odBoxOk 4
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_61 :
    m5b_35bbbba_odBoxOk 4
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_62 :
    m5b_35bbbba_odBoxOk 4
      ⟨101, 103, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_63 :
    m5b_35bbbba_odBoxOk 4
      ⟨103, 105, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_64 :
    m5b_35bbbba_odBoxOk 4
      ⟨105, 107, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_65 :
    m5b_35bbbba_odBoxOk 4
      ⟨107, 111, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_66 :
    m5b_35bbbba_odBoxOk 4
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_67 :
    m5b_35bbbba_odBoxOk 4
      ⟨115, 119, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_68 :
    m5b_35bbbba_odBoxOk 4
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_69 :
    m5b_35bbbba_odBoxOk 4
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_70 :
    m5b_35bbbba_odBoxOk 4
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_71 :
    m5b_35bbbba_odBoxOk 4
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_72 :
    m5b_35bbbba_odBoxOk 4
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_73 :
    m5b_35bbbba_odBoxOk 4
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_74 :
    m5b_35bbbba_odBoxOk 4
      ⟨143, 147, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_75 :
    m5b_35bbbba_odBoxOk 4
      ⟨147, 155, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_76 :
    m5b_35bbbba_odBoxOk 4
      ⟨155, 163, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_77 :
    m5b_35bbbba_odBoxOk 4
      ⟨163, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_78 :
    m5b_35bbbba_odBoxOk 4
      ⟨171, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_79 :
    m5b_35bbbba_odBoxOk 4
      ⟨179, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_80 :
    m5b_35bbbba_odBoxOk 4
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_81 :
    m5b_35bbbba_odBoxOk 4
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_82 :
    m5b_35bbbba_odBoxOk 4
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_83 :
    m5b_35bbbba_odBoxOk 4
      ⟨211, 219, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_84 :
    m5b_35bbbba_odBoxOk 4
      ⟨219, 235, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_85 :
    m5b_35bbbba_odBoxOk 4
      ⟨235, 251, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_86 :
    m5b_35bbbba_odBoxOk 4
      ⟨251, 267, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_87 :
    m5b_35bbbba_odBoxOk 4
      ⟨267, 283, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_88 :
    m5b_35bbbba_odBoxOk 4
      ⟨283, 299, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_89 :
    m5b_35bbbba_odBoxOk 4
      ⟨299, 315, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_90 :
    m5b_35bbbba_odBoxOk 4
      ⟨315, 331, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_91 :
    m5b_35bbbba_odBoxOk 4
      ⟨331, 347, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_92 :
    m5b_35bbbba_odBoxOk 4
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_93 :
    m5b_35bbbba_odBoxOk 4
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 4
      48 1
      97 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 4
      48 1
      5 1 (m5b_35bbbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_59 <|
  hr
private theorem m5b_35bbbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 4
      48 1
      97 8 m5b_35bbbba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbbba_od4_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35bbbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbbba_pPos m5b_35bbbba_pNeg m5b_35bbbba_pPosCol m5b_35bbbba_pNegCol
      4093 4096 10630 10635 8000 4
      48 1
      5 1 m5b_35bbbba_od4_boxes = true :=
  m5b_35bbbba_od4_ok_s0 <|
  m5b_35bbbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
