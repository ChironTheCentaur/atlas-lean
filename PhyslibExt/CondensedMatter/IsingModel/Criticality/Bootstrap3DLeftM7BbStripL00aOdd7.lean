/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Odd Chunk 7 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_od7_0 :
    m7bbsl_00a_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_1 :
    m7bbsl_00a_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_2 :
    m7bbsl_00a_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_3 :
    m7bbsl_00a_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_4 :
    m7bbsl_00a_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_5 :
    m7bbsl_00a_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_6 :
    m7bbsl_00a_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_7 :
    m7bbsl_00a_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_8 :
    m7bbsl_00a_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_9 :
    m7bbsl_00a_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_10 :
    m7bbsl_00a_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_11 :
    m7bbsl_00a_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_12 :
    m7bbsl_00a_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_13 :
    m7bbsl_00a_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_14 :
    m7bbsl_00a_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_15 :
    m7bbsl_00a_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_16 :
    m7bbsl_00a_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_17 :
    m7bbsl_00a_odBoxOk 7
      ⟨281, 282, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_18 :
    m7bbsl_00a_odBoxOk 7
      ⟨282, 283, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_19 :
    m7bbsl_00a_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_20 :
    m7bbsl_00a_odBoxOk 7
      ⟨284, 285, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_21 :
    m7bbsl_00a_odBoxOk 7
      ⟨285, 286, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_22 :
    m7bbsl_00a_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_23 :
    m7bbsl_00a_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_24 :
    m7bbsl_00a_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_25 :
    m7bbsl_00a_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_26 :
    m7bbsl_00a_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_27 :
    m7bbsl_00a_odBoxOk 7
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_28 :
    m7bbsl_00a_odBoxOk 7
      ⟨146, 147, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_29 :
    m7bbsl_00a_odBoxOk 7
      ⟨147, 148, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_30 :
    m7bbsl_00a_odBoxOk 7
      ⟨148, 149, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_31 :
    m7bbsl_00a_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_32 :
    m7bbsl_00a_odBoxOk 7
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_33 :
    m7bbsl_00a_odBoxOk 7
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_34 :
    m7bbsl_00a_odBoxOk 7
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_35 :
    m7bbsl_00a_odBoxOk 7
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_36 :
    m7bbsl_00a_odBoxOk 7
      ⟨77, 78, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_37 :
    m7bbsl_00a_odBoxOk 7
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_38 :
    m7bbsl_00a_odBoxOk 7
      ⟨79, 80, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_39 :
    m7bbsl_00a_odBoxOk 7
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_40 :
    m7bbsl_00a_odBoxOk 7
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_41 :
    m7bbsl_00a_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_42 :
    m7bbsl_00a_odBoxOk 7
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_43 :
    m7bbsl_00a_odBoxOk 7
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_44 :
    m7bbsl_00a_odBoxOk 7
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_45 :
    m7bbsl_00a_odBoxOk 7
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_46 :
    m7bbsl_00a_odBoxOk 7
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_47 :
    m7bbsl_00a_odBoxOk 7
      ⟨44, 45, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_48 :
    m7bbsl_00a_odBoxOk 7
      ⟨45, 46, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_49 :
    m7bbsl_00a_odBoxOk 7
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_50 :
    m7bbsl_00a_odBoxOk 7
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_51 :
    m7bbsl_00a_odBoxOk 7
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_52 :
    m7bbsl_00a_odBoxOk 7
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_53 :
    m7bbsl_00a_odBoxOk 7
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_54 :
    m7bbsl_00a_odBoxOk 7
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_55 :
    m7bbsl_00a_odBoxOk 7
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_56 :
    m7bbsl_00a_odBoxOk 7
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_57 :
    m7bbsl_00a_odBoxOk 7
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_58 :
    m7bbsl_00a_odBoxOk 7
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_59 :
    m7bbsl_00a_odBoxOk 7
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_60 :
    m7bbsl_00a_odBoxOk 7
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_61 :
    m7bbsl_00a_odBoxOk 7
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_62 :
    m7bbsl_00a_odBoxOk 7
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_63 :
    m7bbsl_00a_odBoxOk 7
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_64 :
    m7bbsl_00a_odBoxOk 7
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_65 :
    m7bbsl_00a_odBoxOk 7
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_66 :
    m7bbsl_00a_odBoxOk 7
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_67 :
    m7bbsl_00a_odBoxOk 7
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_68 :
    m7bbsl_00a_odBoxOk 7
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_69 :
    m7bbsl_00a_odBoxOk 7
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_70 :
    m7bbsl_00a_odBoxOk 7
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_71 :
    m7bbsl_00a_odBoxOk 7
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_72 :
    m7bbsl_00a_odBoxOk 7
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_73 :
    m7bbsl_00a_odBoxOk 7
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_74 :
    m7bbsl_00a_odBoxOk 7
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_75 :
    m7bbsl_00a_odBoxOk 7
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_76 :
    m7bbsl_00a_odBoxOk 7
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_77 :
    m7bbsl_00a_odBoxOk 7
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_78 :
    m7bbsl_00a_odBoxOk 7
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_79 :
    m7bbsl_00a_odBoxOk 7
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_80 :
    m7bbsl_00a_odBoxOk 7
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_81 :
    m7bbsl_00a_odBoxOk 7
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_82 :
    m7bbsl_00a_odBoxOk 7
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_83 :
    m7bbsl_00a_odBoxOk 7
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_84 :
    m7bbsl_00a_odBoxOk 7
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_85 :
    m7bbsl_00a_odBoxOk 7
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_86 :
    m7bbsl_00a_odBoxOk 7
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_87 :
    m7bbsl_00a_odBoxOk 7
      ⟨127, 135, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_88 :
    m7bbsl_00a_odBoxOk 7
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_89 :
    m7bbsl_00a_odBoxOk 7
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_90 :
    m7bbsl_00a_odBoxOk 7
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_91 :
    m7bbsl_00a_odBoxOk 7
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_92 :
    m7bbsl_00a_odBoxOk 7
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_93 :
    m7bbsl_00a_odBoxOk 7
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_94 :
    m7bbsl_00a_odBoxOk 7
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 7
      48 1
      57 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 7
      48 1
      8 1 (m7bbsl_00a_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_59 <|
  hr
private theorem m7bbsl_00a_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 7
      48 1
      57 4 m7bbsl_00a_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od7_94 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbsl_00a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 7
      48 1
      8 1 m7bbsl_00a_od7_boxes = true :=
  m7bbsl_00a_od7_ok_s0 <|
  m7bbsl_00a_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
