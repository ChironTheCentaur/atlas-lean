/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od1_0 :
    b4_00ababb_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_1 :
    b4_00ababb_odBoxOk 1
      ⟨33, 35, 16, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_2 :
    b4_00ababb_odBoxOk 1
      ⟨35, 37, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_3 :
    b4_00ababb_odBoxOk 1
      ⟨37, 39, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_4 :
    b4_00ababb_odBoxOk 1
      ⟨39, 41, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_5 :
    b4_00ababb_odBoxOk 1
      ⟨41, 43, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_6 :
    b4_00ababb_odBoxOk 1
      ⟨43, 45, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_7 :
    b4_00ababb_odBoxOk 1
      ⟨45, 47, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_8 :
    b4_00ababb_odBoxOk 1
      ⟨47, 49, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_9 :
    b4_00ababb_odBoxOk 1
      ⟨49, 51, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_10 :
    b4_00ababb_odBoxOk 1
      ⟨51, 53, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_11 :
    b4_00ababb_odBoxOk 1
      ⟨53, 55, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_12 :
    b4_00ababb_odBoxOk 1
      ⟨55, 57, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_13 :
    b4_00ababb_odBoxOk 1
      ⟨57, 59, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_14 :
    b4_00ababb_odBoxOk 1
      ⟨59, 61, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_15 :
    b4_00ababb_odBoxOk 1
      ⟨61, 63, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_16 :
    b4_00ababb_odBoxOk 1
      ⟨63, 65, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_17 :
    b4_00ababb_odBoxOk 1
      ⟨65, 67, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_18 :
    b4_00ababb_odBoxOk 1
      ⟨67, 69, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_19 :
    b4_00ababb_odBoxOk 1
      ⟨69, 71, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_20 :
    b4_00ababb_odBoxOk 1
      ⟨71, 73, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_21 :
    b4_00ababb_odBoxOk 1
      ⟨73, 75, 16, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_22 :
    b4_00ababb_odBoxOk 1
      ⟨75, 77, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_23 :
    b4_00ababb_odBoxOk 1
      ⟨77, 78, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_24 :
    b4_00ababb_odBoxOk 1
      ⟨78, 79, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_25 :
    b4_00ababb_odBoxOk 1
      ⟨79, 80, 16, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_26 :
    b4_00ababb_odBoxOk 1
      ⟨80, 81, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_27 :
    b4_00ababb_odBoxOk 1
      ⟨81, 82, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_28 :
    b4_00ababb_odBoxOk 1
      ⟨82, 83, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_29 :
    b4_00ababb_odBoxOk 1
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_30 :
    b4_00ababb_odBoxOk 1
      ⟨42, 43, 8, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_31 :
    b4_00ababb_odBoxOk 1
      ⟨43, 44, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_32 :
    b4_00ababb_odBoxOk 1
      ⟨44, 45, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_33 :
    b4_00ababb_odBoxOk 1
      ⟨45, 46, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_34 :
    b4_00ababb_odBoxOk 1
      ⟨46, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_35 :
    b4_00ababb_odBoxOk 1
      ⟨47, 48, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_36 :
    b4_00ababb_odBoxOk 1
      ⟨48, 49, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_37 :
    b4_00ababb_odBoxOk 1
      ⟨49, 50, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_38 :
    b4_00ababb_odBoxOk 1
      ⟨50, 51, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_39 :
    b4_00ababb_odBoxOk 1
      ⟨51, 52, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_40 :
    b4_00ababb_odBoxOk 1
      ⟨26, 27, 4, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_41 :
    b4_00ababb_odBoxOk 1
      ⟨27, 28, 4, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_42 :
    b4_00ababb_odBoxOk 1
      ⟨28, 29, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_43 :
    b4_00ababb_odBoxOk 1
      ⟨29, 30, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_44 :
    b4_00ababb_odBoxOk 1
      ⟨30, 31, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_45 :
    b4_00ababb_odBoxOk 1
      ⟨31, 32, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_46 :
    b4_00ababb_odBoxOk 1
      ⟨32, 33, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_47 :
    b4_00ababb_odBoxOk 1
      ⟨33, 34, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_48 :
    b4_00ababb_odBoxOk 1
      ⟨34, 35, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_49 :
    b4_00ababb_odBoxOk 1
      ⟨35, 36, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_50 :
    b4_00ababb_odBoxOk 1
      ⟨36, 37, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_51 :
    b4_00ababb_odBoxOk 1
      ⟨37, 38, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_52 :
    b4_00ababb_odBoxOk 1
      ⟨38, 39, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_53 :
    b4_00ababb_odBoxOk 1
      ⟨39, 40, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_54 :
    b4_00ababb_odBoxOk 1
      ⟨40, 41, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_55 :
    b4_00ababb_odBoxOk 1
      ⟨41, 42, 4, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_56 :
    b4_00ababb_odBoxOk 1
      ⟨42, 43, 4, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_57 :
    b4_00ababb_odBoxOk 1
      ⟨43, 44, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_58 :
    b4_00ababb_odBoxOk 1
      ⟨44, 45, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_59 :
    b4_00ababb_odBoxOk 1
      ⟨45, 46, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_60 :
    b4_00ababb_odBoxOk 1
      ⟨46, 47, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_61 :
    b4_00ababb_odBoxOk 1
      ⟨47, 48, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_62 :
    b4_00ababb_odBoxOk 1
      ⟨48, 49, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_63 :
    b4_00ababb_odBoxOk 1
      ⟨49, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_64 :
    b4_00ababb_odBoxOk 1
      ⟨51, 53, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_65 :
    b4_00ababb_odBoxOk 1
      ⟨53, 55, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_66 :
    b4_00ababb_odBoxOk 1
      ⟨55, 57, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_67 :
    b4_00ababb_odBoxOk 1
      ⟨57, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_68 :
    b4_00ababb_odBoxOk 1
      ⟨59, 61, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_69 :
    b4_00ababb_odBoxOk 1
      ⟨61, 63, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_70 :
    b4_00ababb_odBoxOk 1
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_71 :
    b4_00ababb_odBoxOk 1
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_72 :
    b4_00ababb_odBoxOk 1
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_73 :
    b4_00ababb_odBoxOk 1
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_74 :
    b4_00ababb_odBoxOk 1
      ⟨71, 75, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_75 :
    b4_00ababb_odBoxOk 1
      ⟨75, 79, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_76 :
    b4_00ababb_odBoxOk 1
      ⟨79, 83, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_77 :
    b4_00ababb_odBoxOk 1
      ⟨83, 87, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_78 :
    b4_00ababb_odBoxOk 1
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_79 :
    b4_00ababb_odBoxOk 1
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_80 :
    b4_00ababb_odBoxOk 1
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_81 :
    b4_00ababb_odBoxOk 1
      ⟨99, 103, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_82 :
    b4_00ababb_odBoxOk 1
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_83 :
    b4_00ababb_odBoxOk 1
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_84 :
    b4_00ababb_odBoxOk 1
      ⟨111, 119, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_85 :
    b4_00ababb_odBoxOk 1
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_86 :
    b4_00ababb_odBoxOk 1
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_87 :
    b4_00ababb_odBoxOk 1
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_88 :
    b4_00ababb_odBoxOk 1
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_89 :
    b4_00ababb_odBoxOk 1
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_90 :
    b4_00ababb_odBoxOk 1
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_91 :
    b4_00ababb_odBoxOk 1
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_92 :
    b4_00ababb_odBoxOk 1
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_93 :
    b4_00ababb_odBoxOk 1
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 1
      48 1
      46 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 1
      48 1
      2 1 (b4_00ababb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_59 <|
  hr
private theorem b4_00ababb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 1
      48 1
      46 4 b4_00ababb_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od1_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 1
      48 1
      2 1 b4_00ababb_od1_boxes = true :=
  b4_00ababb_od1_ok_s0 <|
  b4_00ababb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
