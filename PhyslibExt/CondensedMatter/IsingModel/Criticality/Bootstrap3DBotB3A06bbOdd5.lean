/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A06bbCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5184]x[1.2405,1.242]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3a_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_06bb_od5_0 :
    b3a_06bb_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_1 :
    b3a_06bb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_2 :
    b3a_06bb_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_3 :
    b3a_06bb_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_4 :
    b3a_06bb_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_5 :
    b3a_06bb_odBoxOk 5
      ⟨203, 204, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_6 :
    b3a_06bb_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_7 :
    b3a_06bb_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_8 :
    b3a_06bb_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_9 :
    b3a_06bb_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_10 :
    b3a_06bb_odBoxOk 5
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_11 :
    b3a_06bb_odBoxOk 5
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_12 :
    b3a_06bb_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_13 :
    b3a_06bb_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_14 :
    b3a_06bb_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_15 :
    b3a_06bb_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_16 :
    b3a_06bb_odBoxOk 5
      ⟨107, 108, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_17 :
    b3a_06bb_odBoxOk 5
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_18 :
    b3a_06bb_odBoxOk 5
      ⟨109, 110, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_19 :
    b3a_06bb_odBoxOk 5
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_20 :
    b3a_06bb_odBoxOk 5
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_21 :
    b3a_06bb_odBoxOk 5
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_22 :
    b3a_06bb_odBoxOk 5
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_23 :
    b3a_06bb_odBoxOk 5
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_24 :
    b3a_06bb_odBoxOk 5
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_25 :
    b3a_06bb_odBoxOk 5
      ⟨116, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_26 :
    b3a_06bb_odBoxOk 5
      ⟨117, 118, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_27 :
    b3a_06bb_odBoxOk 5
      ⟨59, 60, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_28 :
    b3a_06bb_odBoxOk 5
      ⟨60, 61, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_29 :
    b3a_06bb_odBoxOk 5
      ⟨61, 62, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_30 :
    b3a_06bb_odBoxOk 5
      ⟨62, 63, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_31 :
    b3a_06bb_odBoxOk 5
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_32 :
    b3a_06bb_odBoxOk 5
      ⟨64, 65, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_33 :
    b3a_06bb_odBoxOk 5
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_34 :
    b3a_06bb_odBoxOk 5
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_35 :
    b3a_06bb_odBoxOk 5
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_36 :
    b3a_06bb_odBoxOk 5
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_37 :
    b3a_06bb_odBoxOk 5
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_38 :
    b3a_06bb_odBoxOk 5
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_39 :
    b3a_06bb_odBoxOk 5
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_40 :
    b3a_06bb_odBoxOk 5
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_41 :
    b3a_06bb_odBoxOk 5
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_42 :
    b3a_06bb_odBoxOk 5
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_43 :
    b3a_06bb_odBoxOk 5
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_44 :
    b3a_06bb_odBoxOk 5
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_45 :
    b3a_06bb_odBoxOk 5
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_46 :
    b3a_06bb_odBoxOk 5
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_47 :
    b3a_06bb_odBoxOk 5
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_48 :
    b3a_06bb_odBoxOk 5
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_49 :
    b3a_06bb_odBoxOk 5
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_50 :
    b3a_06bb_odBoxOk 5
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_51 :
    b3a_06bb_odBoxOk 5
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_52 :
    b3a_06bb_odBoxOk 5
      ⟨42, 43, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_53 :
    b3a_06bb_odBoxOk 5
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_54 :
    b3a_06bb_odBoxOk 5
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_55 :
    b3a_06bb_odBoxOk 5
      ⟨45, 46, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_56 :
    b3a_06bb_odBoxOk 5
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_57 :
    b3a_06bb_odBoxOk 5
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_58 :
    b3a_06bb_odBoxOk 5
      ⟨48, 49, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_59 :
    b3a_06bb_odBoxOk 5
      ⟨49, 50, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_60 :
    b3a_06bb_odBoxOk 5
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_61 :
    b3a_06bb_odBoxOk 5
      ⟨51, 52, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_62 :
    b3a_06bb_odBoxOk 5
      ⟨52, 53, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_63 :
    b3a_06bb_odBoxOk 5
      ⟨53, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_64 :
    b3a_06bb_odBoxOk 5
      ⟨55, 57, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_65 :
    b3a_06bb_odBoxOk 5
      ⟨57, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_66 :
    b3a_06bb_odBoxOk 5
      ⟨59, 61, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_67 :
    b3a_06bb_odBoxOk 5
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_68 :
    b3a_06bb_odBoxOk 5
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_69 :
    b3a_06bb_odBoxOk 5
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_70 :
    b3a_06bb_odBoxOk 5
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_71 :
    b3a_06bb_odBoxOk 5
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_72 :
    b3a_06bb_odBoxOk 5
      ⟨71, 73, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_73 :
    b3a_06bb_odBoxOk 5
      ⟨73, 75, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_74 :
    b3a_06bb_odBoxOk 5
      ⟨75, 79, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_75 :
    b3a_06bb_odBoxOk 5
      ⟨79, 83, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_76 :
    b3a_06bb_odBoxOk 5
      ⟨83, 87, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_77 :
    b3a_06bb_odBoxOk 5
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_78 :
    b3a_06bb_odBoxOk 5
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_79 :
    b3a_06bb_odBoxOk 5
      ⟨95, 99, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_80 :
    b3a_06bb_odBoxOk 5
      ⟨99, 103, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_81 :
    b3a_06bb_odBoxOk 5
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_82 :
    b3a_06bb_odBoxOk 5
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_83 :
    b3a_06bb_odBoxOk 5
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_84 :
    b3a_06bb_odBoxOk 5
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_85 :
    b3a_06bb_odBoxOk 5
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_86 :
    b3a_06bb_odBoxOk 5
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_87 :
    b3a_06bb_odBoxOk 5
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_88 :
    b3a_06bb_odBoxOk 5
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_89 :
    b3a_06bb_odBoxOk 5
      ⟨151, 159, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_90 :
    b3a_06bb_odBoxOk 5
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_91 :
    b3a_06bb_odBoxOk 5
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_92 :
    b3a_06bb_odBoxOk 5
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_93 :
    b3a_06bb_odBoxOk 5
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_06bb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_06bb_pPos b3a_06bb_pNeg b3a_06bb_pPosCol b3a_06bb_pNegCol
      5170 5184 12405 12420 10000 5
      48 1
      50 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_06bb_pPos b3a_06bb_pNeg b3a_06bb_pPosCol b3a_06bb_pNegCol
      5170 5184 12405 12420 10000 5
      48 1
      6 1 (b3a_06bb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_59 <|
  hr
private theorem b3a_06bb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_06bb_pPos b3a_06bb_pNeg b3a_06bb_pPosCol b3a_06bb_pNegCol
      5170 5184 12405 12420 10000 5
      48 1
      50 4 b3a_06bb_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_06bb_od5_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_06bb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_06bb_pPos b3a_06bb_pNeg b3a_06bb_pPosCol b3a_06bb_pNegCol
      5170 5184 12405 12420 10000 5
      48 1
      6 1 b3a_06bb_od5_boxes = true :=
  b3a_06bb_od5_ok_s0 <|
  b3a_06bb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
