/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17baCore

/-!
# Mixed Odd Chunk 1 for `[0.5105,0.512]x[1.235,1.2375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5a_17ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17ba_od2_0 :
    m5a_17ba_odBoxOk 2
      ⟨24, 25, 8, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_1 :
    m5a_17ba_odBoxOk 2
      ⟨50, 51, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_2 :
    m5a_17ba_odBoxOk 2
      ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_3 :
    m5a_17ba_odBoxOk 2
      ⟨52, 53, 16, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_4 :
    m5a_17ba_odBoxOk 2
      ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_5 :
    m5a_17ba_odBoxOk 2
      ⟨107, 108, 32, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_6 :
    m5a_17ba_odBoxOk 2
      ⟨216, 217, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_7 :
    m5a_17ba_odBoxOk 2
      ⟨217, 218, 64, 37, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_8 :
    m5a_17ba_odBoxOk 2
      ⟨218, 219, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_9 :
    m5a_17ba_odBoxOk 2
      ⟨219, 220, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_10 :
    m5a_17ba_odBoxOk 2
      ⟨110, 111, 32, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_11 :
    m5a_17ba_odBoxOk 2
      ⟨111, 112, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_12 :
    m5a_17ba_odBoxOk 2
      ⟨112, 113, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_13 :
    m5a_17ba_odBoxOk 2
      ⟨113, 114, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_14 :
    m5a_17ba_odBoxOk 2
      ⟨114, 115, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_15 :
    m5a_17ba_odBoxOk 2
      ⟨115, 116, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_16 :
    m5a_17ba_odBoxOk 2
      ⟨58, 59, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_17 :
    m5a_17ba_odBoxOk 2
      ⟨59, 60, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_18 :
    m5a_17ba_odBoxOk 2
      ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_19 :
    m5a_17ba_odBoxOk 2
      ⟨61, 62, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_20 :
    m5a_17ba_odBoxOk 2
      ⟨62, 63, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_21 :
    m5a_17ba_odBoxOk 2
      ⟨63, 64, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_22 :
    m5a_17ba_odBoxOk 2
      ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_23 :
    m5a_17ba_odBoxOk 2
      ⟨65, 66, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_24 :
    m5a_17ba_odBoxOk 2
      ⟨66, 67, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_25 :
    m5a_17ba_odBoxOk 2
      ⟨67, 68, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_26 :
    m5a_17ba_odBoxOk 2
      ⟨68, 69, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_27 :
    m5a_17ba_odBoxOk 2
      ⟨69, 70, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_28 :
    m5a_17ba_odBoxOk 2
      ⟨70, 71, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_29 :
    m5a_17ba_odBoxOk 2
      ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_30 :
    m5a_17ba_odBoxOk 2
      ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_31 :
    m5a_17ba_odBoxOk 2
      ⟨73, 74, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_32 :
    m5a_17ba_odBoxOk 2
      ⟨74, 75, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_33 :
    m5a_17ba_odBoxOk 2
      ⟨150, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_34 :
    m5a_17ba_odBoxOk 2
      ⟨151, 152, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_35 :
    m5a_17ba_odBoxOk 2
      ⟨152, 153, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_36 :
    m5a_17ba_odBoxOk 2
      ⟨153, 154, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_37 :
    m5a_17ba_odBoxOk 2
      ⟨154, 155, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_38 :
    m5a_17ba_odBoxOk 2
      ⟨155, 156, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_39 :
    m5a_17ba_odBoxOk 2
      ⟨156, 157, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_40 :
    m5a_17ba_odBoxOk 2
      ⟨157, 158, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_41 :
    m5a_17ba_odBoxOk 2
      ⟨158, 159, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_42 :
    m5a_17ba_odBoxOk 2
      ⟨159, 160, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_43 :
    m5a_17ba_odBoxOk 2
      ⟨80, 81, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_44 :
    m5a_17ba_odBoxOk 2
      ⟨81, 82, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_45 :
    m5a_17ba_odBoxOk 2
      ⟨82, 83, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_46 :
    m5a_17ba_odBoxOk 2
      ⟨83, 84, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_47 :
    m5a_17ba_odBoxOk 2
      ⟨84, 85, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_48 :
    m5a_17ba_odBoxOk 2
      ⟨85, 87, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_49 :
    m5a_17ba_odBoxOk 2
      ⟨87, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_50 :
    m5a_17ba_odBoxOk 2
      ⟨89, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_51 :
    m5a_17ba_odBoxOk 2
      ⟨91, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_52 :
    m5a_17ba_odBoxOk 2
      ⟨93, 95, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_53 :
    m5a_17ba_odBoxOk 2
      ⟨95, 99, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_54 :
    m5a_17ba_odBoxOk 2
      ⟨99, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_55 :
    m5a_17ba_odBoxOk 2
      ⟨103, 107, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_56 :
    m5a_17ba_odBoxOk 2
      ⟨107, 111, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_57 :
    m5a_17ba_odBoxOk 2
      ⟨111, 115, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_58 :
    m5a_17ba_odBoxOk 2
      ⟨115, 119, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_59 :
    m5a_17ba_odBoxOk 2
      ⟨119, 127, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_60 :
    m5a_17ba_odBoxOk 2
      ⟨127, 135, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_61 :
    m5a_17ba_odBoxOk 2
      ⟨135, 143, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_62 :
    m5a_17ba_odBoxOk 2
      ⟨143, 151, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_63 :
    m5a_17ba_odBoxOk 2
      ⟨151, 159, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_64 :
    m5a_17ba_odBoxOk 2
      ⟨159, 167, 16, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_65 :
    m5a_17ba_odBoxOk 2
      ⟨167, 175, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_66 :
    m5a_17ba_odBoxOk 2
      ⟨175, 183, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_67 :
    m5a_17ba_odBoxOk 2
      ⟨183, 199, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_68 :
    m5a_17ba_odBoxOk 2
      ⟨199, 215, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_69 :
    m5a_17ba_odBoxOk 2
      ⟨215, 231, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_70 :
    m5a_17ba_odBoxOk 2
      ⟨231, 247, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_71 :
    m5a_17ba_odBoxOk 2
      ⟨247, 263, 16, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_72 :
    m5a_17ba_odBoxOk 2
      ⟨263, 279, 16, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_73 :
    m5a_17ba_odBoxOk 2
      ⟨279, 295, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_74 :
    m5a_17ba_odBoxOk 2
      ⟨295, 311, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_75 :
    m5a_17ba_odBoxOk 2
      ⟨311, 327, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_76 :
    m5a_17ba_odBoxOk 2
      ⟨327, 359, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_77 :
    m5a_17ba_odBoxOk 2
      ⟨359, 391, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_78 :
    m5a_17ba_odBoxOk 2
      ⟨391, 423, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_79 :
    m5a_17ba_odBoxOk 2
      ⟨423, 455, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_80 :
    m5a_17ba_odBoxOk 2
      ⟨455, 487, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_81 :
    m5a_17ba_odBoxOk 2
      ⟨487, 519, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_82 :
    m5a_17ba_odBoxOk 2
      ⟨519, 551, 16, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_83 :
    m5a_17ba_odBoxOk 2
      ⟨551, 583, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_84 :
    m5a_17ba_odBoxOk 2
      ⟨583, 640, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17ba_pPos m5a_17ba_pNeg m5a_17ba_pPosCol m5a_17ba_pNegCol
      1021 1024 2470 2475 2000 2
      40 1
      127 16 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17ba_pPos m5a_17ba_pNeg m5a_17ba_pPosCol m5a_17ba_pNegCol
      1021 1024 2470 2475 2000 2
      40 1
      3 1 (m5a_17ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_59 <|
  hr
private theorem m5a_17ba_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17ba_pPos m5a_17ba_pNeg m5a_17ba_pPosCol m5a_17ba_pNegCol
      1021 1024 2470 2475 2000 2
      40 1
      127 16 m5a_17ba_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od2_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5a_17ba_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17ba_pPos m5a_17ba_pNeg m5a_17ba_pPosCol m5a_17ba_pNegCol
      1021 1024 2470 2475 2000 2
      40 1
      3 1 m5a_17ba_od2_boxes = true :=
  m5a_17ba_od2_ok_s0 <|
  m5a_17ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
