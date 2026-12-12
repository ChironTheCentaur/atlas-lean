/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B22bCore

/-!
# Mixed Odd Chunk 7 for `[0.516,0.517]x[1.3125,1.315]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m8b_22b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_22b_od7_0 :
    m8b_22b_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_1 :
    m8b_22b_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_2 :
    m8b_22b_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_3 :
    m8b_22b_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_4 :
    m8b_22b_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_5 :
    m8b_22b_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_6 :
    m8b_22b_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_7 :
    m8b_22b_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_8 :
    m8b_22b_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_9 :
    m8b_22b_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_10 :
    m8b_22b_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_11 :
    m8b_22b_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_12 :
    m8b_22b_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_13 :
    m8b_22b_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_14 :
    m8b_22b_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_15 :
    m8b_22b_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_16 :
    m8b_22b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_17 :
    m8b_22b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_18 :
    m8b_22b_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_19 :
    m8b_22b_odBoxOk 7
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_20 :
    m8b_22b_odBoxOk 7
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_21 :
    m8b_22b_odBoxOk 7
      ⟨141, 142, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_22 :
    m8b_22b_odBoxOk 7
      ⟨142, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_23 :
    m8b_22b_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_24 :
    m8b_22b_odBoxOk 7
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_25 :
    m8b_22b_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_26 :
    m8b_22b_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_27 :
    m8b_22b_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_28 :
    m8b_22b_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_29 :
    m8b_22b_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_30 :
    m8b_22b_odBoxOk 7
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_31 :
    m8b_22b_odBoxOk 7
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_32 :
    m8b_22b_odBoxOk 7
      ⟨76, 77, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_33 :
    m8b_22b_odBoxOk 7
      ⟨77, 78, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_34 :
    m8b_22b_odBoxOk 7
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_35 :
    m8b_22b_odBoxOk 7
      ⟨79, 80, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_36 :
    m8b_22b_odBoxOk 7
      ⟨80, 81, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_37 :
    m8b_22b_odBoxOk 7
      ⟨81, 82, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_38 :
    m8b_22b_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_39 :
    m8b_22b_odBoxOk 7
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_40 :
    m8b_22b_odBoxOk 7
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_41 :
    m8b_22b_odBoxOk 7
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_42 :
    m8b_22b_odBoxOk 7
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_43 :
    m8b_22b_odBoxOk 7
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_44 :
    m8b_22b_odBoxOk 7
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_45 :
    m8b_22b_odBoxOk 7
      ⟨89, 90, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_46 :
    m8b_22b_odBoxOk 7
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_47 :
    m8b_22b_odBoxOk 7
      ⟨91, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_48 :
    m8b_22b_odBoxOk 7
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_49 :
    m8b_22b_odBoxOk 7
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_50 :
    m8b_22b_odBoxOk 7
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_51 :
    m8b_22b_odBoxOk 7
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_52 :
    m8b_22b_odBoxOk 7
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_53 :
    m8b_22b_odBoxOk 7
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_54 :
    m8b_22b_odBoxOk 7
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_55 :
    m8b_22b_odBoxOk 7
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_56 :
    m8b_22b_odBoxOk 7
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_57 :
    m8b_22b_odBoxOk 7
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_58 :
    m8b_22b_odBoxOk 7
      ⟨113, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_59 :
    m8b_22b_odBoxOk 7
      ⟨115, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_60 :
    m8b_22b_odBoxOk 7
      ⟨117, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_61 :
    m8b_22b_odBoxOk 7
      ⟨121, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_62 :
    m8b_22b_odBoxOk 7
      ⟨125, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_63 :
    m8b_22b_odBoxOk 7
      ⟨129, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_64 :
    m8b_22b_odBoxOk 7
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_65 :
    m8b_22b_odBoxOk 7
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_66 :
    m8b_22b_odBoxOk 7
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_67 :
    m8b_22b_odBoxOk 7
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_68 :
    m8b_22b_odBoxOk 7
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_69 :
    m8b_22b_odBoxOk 7
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_70 :
    m8b_22b_odBoxOk 7
      ⟨157, 165, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_71 :
    m8b_22b_odBoxOk 7
      ⟨165, 173, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_72 :
    m8b_22b_odBoxOk 7
      ⟨173, 181, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_73 :
    m8b_22b_odBoxOk 7
      ⟨181, 189, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_74 :
    m8b_22b_odBoxOk 7
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_75 :
    m8b_22b_odBoxOk 7
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_76 :
    m8b_22b_odBoxOk 7
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_77 :
    m8b_22b_odBoxOk 7
      ⟨213, 221, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_78 :
    m8b_22b_odBoxOk 7
      ⟨221, 229, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_79 :
    m8b_22b_odBoxOk 7
      ⟨229, 237, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_80 :
    m8b_22b_odBoxOk 7
      ⟨237, 253, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_81 :
    m8b_22b_odBoxOk 7
      ⟨253, 269, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_82 :
    m8b_22b_odBoxOk 7
      ⟨269, 285, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_83 :
    m8b_22b_odBoxOk 7
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_84 :
    m8b_22b_odBoxOk 7
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_85 :
    m8b_22b_odBoxOk 7
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_86 :
    m8b_22b_odBoxOk 7
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_87 :
    m8b_22b_odBoxOk 7
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_88 :
    m8b_22b_odBoxOk 7
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_22b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_pPos m8b_22b_pNeg m8b_22b_pPosCol m8b_22b_pNegCol
      1032 1034 2625 2630 2000 7
      48 1
      117 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_pPos m8b_22b_pNeg m8b_22b_pPosCol m8b_22b_pNegCol
      1032 1034 2625 2630 2000 7
      48 1
      8 1 (m8b_22b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_59 <|
  hr
private theorem m8b_22b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_pPos m8b_22b_pNeg m8b_22b_pPosCol m8b_22b_pNegCol
      1032 1034 2625 2630 2000 7
      48 1
      117 8 m8b_22b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_22b_od7_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_22b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_pPos m8b_22b_pNeg m8b_22b_pPosCol m8b_22b_pNegCol
      1032 1034 2625 2630 2000 7
      48 1
      8 1 m8b_22b_od7_boxes = true :=
  m8b_22b_od7_ok_s0 <|
  m8b_22b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
