/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00bCore

/-!
# Mixed Odd Chunk 9 for `[0.517175,0.51735]x[1.3986,1.3988]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6r4c_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_00b_od9_0 :
    b6r4c_00b_odBoxOk 9
      ⟨160, 161, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_1 :
    b6r4c_00b_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_2 :
    b6r4c_00b_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_3 :
    b6r4c_00b_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_4 :
    b6r4c_00b_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_5 :
    b6r4c_00b_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_6 :
    b6r4c_00b_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_7 :
    b6r4c_00b_odBoxOk 9
      ⟨167, 168, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_8 :
    b6r4c_00b_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_9 :
    b6r4c_00b_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_10 :
    b6r4c_00b_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_11 :
    b6r4c_00b_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_12 :
    b6r4c_00b_odBoxOk 9
      ⟨679, 680, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_13 :
    b6r4c_00b_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_14 :
    b6r4c_00b_odBoxOk 9
      ⟨681, 682, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_15 :
    b6r4c_00b_odBoxOk 9
      ⟨682, 683, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_16 :
    b6r4c_00b_odBoxOk 9
      ⟨683, 684, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_17 :
    b6r4c_00b_odBoxOk 9
      ⟨684, 685, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_18 :
    b6r4c_00b_odBoxOk 9
      ⟨685, 686, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_19 :
    b6r4c_00b_odBoxOk 9
      ⟨686, 687, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_20 :
    b6r4c_00b_odBoxOk 9
      ⟨687, 688, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_21 :
    b6r4c_00b_odBoxOk 9
      ⟨344, 345, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_22 :
    b6r4c_00b_odBoxOk 9
      ⟨345, 346, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_23 :
    b6r4c_00b_odBoxOk 9
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_24 :
    b6r4c_00b_odBoxOk 9
      ⟨347, 348, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_25 :
    b6r4c_00b_odBoxOk 9
      ⟨174, 175, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_26 :
    b6r4c_00b_odBoxOk 9
      ⟨175, 176, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_27 :
    b6r4c_00b_odBoxOk 9
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_28 :
    b6r4c_00b_odBoxOk 9
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_29 :
    b6r4c_00b_odBoxOk 9
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_30 :
    b6r4c_00b_odBoxOk 9
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_31 :
    b6r4c_00b_odBoxOk 9
      ⟨90, 91, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_32 :
    b6r4c_00b_odBoxOk 9
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_33 :
    b6r4c_00b_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_34 :
    b6r4c_00b_odBoxOk 9
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_35 :
    b6r4c_00b_odBoxOk 9
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_36 :
    b6r4c_00b_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_37 :
    b6r4c_00b_odBoxOk 9
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_38 :
    b6r4c_00b_odBoxOk 9
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_39 :
    b6r4c_00b_odBoxOk 9
      ⟨49, 50, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_40 :
    b6r4c_00b_odBoxOk 9
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_41 :
    b6r4c_00b_odBoxOk 9
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_42 :
    b6r4c_00b_odBoxOk 9
      ⟨52, 53, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_43 :
    b6r4c_00b_odBoxOk 9
      ⟨53, 54, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_44 :
    b6r4c_00b_odBoxOk 9
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_45 :
    b6r4c_00b_odBoxOk 9
      ⟨55, 56, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_46 :
    b6r4c_00b_odBoxOk 9
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_47 :
    b6r4c_00b_odBoxOk 9
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_48 :
    b6r4c_00b_odBoxOk 9
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_49 :
    b6r4c_00b_odBoxOk 9
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_50 :
    b6r4c_00b_odBoxOk 9
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_51 :
    b6r4c_00b_odBoxOk 9
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_52 :
    b6r4c_00b_odBoxOk 9
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_53 :
    b6r4c_00b_odBoxOk 9
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_54 :
    b6r4c_00b_odBoxOk 9
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_55 :
    b6r4c_00b_odBoxOk 9
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_56 :
    b6r4c_00b_odBoxOk 9
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_57 :
    b6r4c_00b_odBoxOk 9
      ⟨34, 35, 2, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_58 :
    b6r4c_00b_odBoxOk 9
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_59 :
    b6r4c_00b_odBoxOk 9
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_60 :
    b6r4c_00b_odBoxOk 9
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_61 :
    b6r4c_00b_odBoxOk 9
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_62 :
    b6r4c_00b_odBoxOk 9
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_63 :
    b6r4c_00b_odBoxOk 9
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_64 :
    b6r4c_00b_odBoxOk 9
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_65 :
    b6r4c_00b_odBoxOk 9
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_66 :
    b6r4c_00b_odBoxOk 9
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_67 :
    b6r4c_00b_odBoxOk 9
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_68 :
    b6r4c_00b_odBoxOk 9
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_69 :
    b6r4c_00b_odBoxOk 9
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_70 :
    b6r4c_00b_odBoxOk 9
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_71 :
    b6r4c_00b_odBoxOk 9
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_72 :
    b6r4c_00b_odBoxOk 9
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_73 :
    b6r4c_00b_odBoxOk 9
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_74 :
    b6r4c_00b_odBoxOk 9
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_75 :
    b6r4c_00b_odBoxOk 9
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_76 :
    b6r4c_00b_odBoxOk 9
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_77 :
    b6r4c_00b_odBoxOk 9
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_78 :
    b6r4c_00b_odBoxOk 9
      ⟨55, 57, 2, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_79 :
    b6r4c_00b_odBoxOk 9
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_80 :
    b6r4c_00b_odBoxOk 9
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_81 :
    b6r4c_00b_odBoxOk 9
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_82 :
    b6r4c_00b_odBoxOk 9
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_83 :
    b6r4c_00b_odBoxOk 9
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_84 :
    b6r4c_00b_odBoxOk 9
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_85 :
    b6r4c_00b_odBoxOk 9
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_86 :
    b6r4c_00b_odBoxOk 9
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_87 :
    b6r4c_00b_odBoxOk 9
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_88 :
    b6r4c_00b_odBoxOk 9
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_89 :
    b6r4c_00b_odBoxOk 9
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_90 :
    b6r4c_00b_odBoxOk 9
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_91 :
    b6r4c_00b_odBoxOk 9
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_92 :
    b6r4c_00b_odBoxOk 9
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_93 :
    b6r4c_00b_odBoxOk 9
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_94 :
    b6r4c_00b_odBoxOk 9
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_95 :
    b6r4c_00b_odBoxOk 9
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_96 :
    b6r4c_00b_odBoxOk 9
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_97 :
    b6r4c_00b_odBoxOk 9
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 9
      48 1
      37 2 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 9
      48 1
      10 1 (b6r4c_00b_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_59 <|
  hr
private theorem b6r4c_00b_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 9
      48 1
      37 2 b6r4c_00b_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_od9_97 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_00b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_pPos b6r4c_00b_pNeg b6r4c_00b_pPosCol b6r4c_00b_pNegCol
      20687 20694 55944 55952 40000 9
      48 1
      10 1 b6r4c_00b_od9_boxes = true :=
  b6r4c_00b_od9_ok_s0 <|
  b6r4c_00b_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
