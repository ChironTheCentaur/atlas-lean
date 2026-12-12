/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.5184]x[1.3675,1.36875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b4_09bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_09bba_od1_0 :
    b4_09bba_odBoxOk 1
      ⟨64, 65, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_1 :
    b4_09bba_odBoxOk 1
      ⟨65, 67, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_2 :
    b4_09bba_odBoxOk 1
      ⟨67, 71, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_3 :
    b4_09bba_odBoxOk 1
      ⟨71, 75, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_4 :
    b4_09bba_odBoxOk 1
      ⟨75, 79, 32, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_5 :
    b4_09bba_odBoxOk 1
      ⟨79, 83, 32, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_6 :
    b4_09bba_odBoxOk 1
      ⟨83, 87, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_7 :
    b4_09bba_odBoxOk 1
      ⟨87, 91, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_8 :
    b4_09bba_odBoxOk 1
      ⟨91, 95, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_9 :
    b4_09bba_odBoxOk 1
      ⟨95, 99, 32, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_10 :
    b4_09bba_odBoxOk 1
      ⟨99, 103, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_11 :
    b4_09bba_odBoxOk 1
      ⟨103, 107, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_12 :
    b4_09bba_odBoxOk 1
      ⟨107, 111, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_13 :
    b4_09bba_odBoxOk 1
      ⟨111, 115, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_14 :
    b4_09bba_odBoxOk 1
      ⟨115, 119, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_15 :
    b4_09bba_odBoxOk 1
      ⟨119, 123, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_16 :
    b4_09bba_odBoxOk 1
      ⟨123, 127, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_17 :
    b4_09bba_odBoxOk 1
      ⟨127, 131, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_18 :
    b4_09bba_odBoxOk 1
      ⟨131, 135, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_19 :
    b4_09bba_odBoxOk 1
      ⟨135, 139, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_20 :
    b4_09bba_odBoxOk 1
      ⟨139, 143, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_21 :
    b4_09bba_odBoxOk 1
      ⟨143, 147, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_22 :
    b4_09bba_odBoxOk 1
      ⟨147, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_23 :
    b4_09bba_odBoxOk 1
      ⟨151, 153, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_24 :
    b4_09bba_odBoxOk 1
      ⟨153, 155, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_25 :
    b4_09bba_odBoxOk 1
      ⟨155, 157, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_26 :
    b4_09bba_odBoxOk 1
      ⟨157, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_27 :
    b4_09bba_odBoxOk 1
      ⟨159, 161, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_28 :
    b4_09bba_odBoxOk 1
      ⟨161, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_29 :
    b4_09bba_odBoxOk 1
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_30 :
    b4_09bba_odBoxOk 1
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_31 :
    b4_09bba_odBoxOk 1
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_32 :
    b4_09bba_odBoxOk 1
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_33 :
    b4_09bba_odBoxOk 1
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_34 :
    b4_09bba_odBoxOk 1
      ⟨173, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_35 :
    b4_09bba_odBoxOk 1
      ⟨177, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_36 :
    b4_09bba_odBoxOk 1
      ⟨181, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_37 :
    b4_09bba_odBoxOk 1
      ⟨185, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_38 :
    b4_09bba_odBoxOk 1
      ⟨189, 193, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_39 :
    b4_09bba_odBoxOk 1
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_40 :
    b4_09bba_odBoxOk 1
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_41 :
    b4_09bba_odBoxOk 1
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_42 :
    b4_09bba_odBoxOk 1
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_43 :
    b4_09bba_odBoxOk 1
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_44 :
    b4_09bba_odBoxOk 1
      ⟨213, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_45 :
    b4_09bba_odBoxOk 1
      ⟨221, 229, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_46 :
    b4_09bba_odBoxOk 1
      ⟨229, 237, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_47 :
    b4_09bba_odBoxOk 1
      ⟨237, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_48 :
    b4_09bba_odBoxOk 1
      ⟨245, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_49 :
    b4_09bba_odBoxOk 1
      ⟨253, 261, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_50 :
    b4_09bba_odBoxOk 1
      ⟨261, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_51 :
    b4_09bba_odBoxOk 1
      ⟨269, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_52 :
    b4_09bba_odBoxOk 1
      ⟨277, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_53 :
    b4_09bba_odBoxOk 1
      ⟨285, 293, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_54 :
    b4_09bba_odBoxOk 1
      ⟨293, 301, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_55 :
    b4_09bba_odBoxOk 1
      ⟨301, 309, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_56 :
    b4_09bba_odBoxOk 1
      ⟨309, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_57 :
    b4_09bba_odBoxOk 1
      ⟨317, 325, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_58 :
    b4_09bba_odBoxOk 1
      ⟨325, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_59 :
    b4_09bba_odBoxOk 1
      ⟨333, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_60 :
    b4_09bba_odBoxOk 1
      ⟨341, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_61 :
    b4_09bba_odBoxOk 1
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_62 :
    b4_09bba_odBoxOk 1
      ⟨357, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_63 :
    b4_09bba_odBoxOk 1
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_64 :
    b4_09bba_odBoxOk 1
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_65 :
    b4_09bba_odBoxOk 1
      ⟨381, 389, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_66 :
    b4_09bba_odBoxOk 1
      ⟨389, 397, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_67 :
    b4_09bba_odBoxOk 1
      ⟨397, 413, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_68 :
    b4_09bba_odBoxOk 1
      ⟨413, 429, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_69 :
    b4_09bba_odBoxOk 1
      ⟨429, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_70 :
    b4_09bba_odBoxOk 1
      ⟨445, 461, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_71 :
    b4_09bba_odBoxOk 1
      ⟨461, 477, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_72 :
    b4_09bba_odBoxOk 1
      ⟨477, 493, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_73 :
    b4_09bba_odBoxOk 1
      ⟨493, 509, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_74 :
    b4_09bba_odBoxOk 1
      ⟨509, 525, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_75 :
    b4_09bba_odBoxOk 1
      ⟨525, 541, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_76 :
    b4_09bba_odBoxOk 1
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_77 :
    b4_09bba_odBoxOk 1
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_78 :
    b4_09bba_odBoxOk 1
      ⟨573, 605, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_79 :
    b4_09bba_odBoxOk 1
      ⟨605, 637, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_80 :
    b4_09bba_odBoxOk 1
      ⟨637, 669, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_81 :
    b4_09bba_odBoxOk 1
      ⟨669, 701, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_82 :
    b4_09bba_odBoxOk 1
      ⟨701, 733, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_83 :
    b4_09bba_odBoxOk 1
      ⟨733, 765, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_84 :
    b4_09bba_odBoxOk 1
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_85 :
    b4_09bba_odBoxOk 1
      ⟨797, 829, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_86 :
    b4_09bba_odBoxOk 1
      ⟨829, 861, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_87 :
    b4_09bba_odBoxOk 1
      ⟨861, 893, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_88 :
    b4_09bba_odBoxOk 1
      ⟨893, 957, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_89 :
    b4_09bba_odBoxOk 1
      ⟨957, 1021, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_90 :
    b4_09bba_odBoxOk 1
      ⟨1021, 1085, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_91 :
    b4_09bba_odBoxOk 1
      ⟨1085, 1149, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_92 :
    b4_09bba_odBoxOk 1
      ⟨1149, 1213, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_93 :
    b4_09bba_odBoxOk 1
      ⟨1213, 1277, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_94 :
    b4_09bba_odBoxOk 1
      ⟨1277, 1341, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_95 :
    b4_09bba_odBoxOk 1
      ⟨1341, 1405, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_96 :
    b4_09bba_odBoxOk 1
      ⟨1405, 1469, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_97 :
    b4_09bba_odBoxOk 1
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09bba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bba_pPos b4_09bba_pNeg b4_09bba_pPosCol b4_09bba_pNegCol
      10354 10368 27350 27375 20000 1
      48 1
      341 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bba_pPos b4_09bba_pNeg b4_09bba_pPosCol b4_09bba_pNegCol
      10354 10368 27350 27375 20000 1
      48 1
      2 1 (b4_09bba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_59 <|
  hr
private theorem b4_09bba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bba_pPos b4_09bba_pNeg b4_09bba_pPosCol b4_09bba_pNegCol
      10354 10368 27350 27375 20000 1
      48 1
      341 32 b4_09bba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09bba_od1_97 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_09bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bba_pPos b4_09bba_pNeg b4_09bba_pPosCol b4_09bba_pNegCol
      10354 10368 27350 27375 20000 1
      48 1
      2 1 b4_09bba_od1_boxes = true :=
  b4_09bba_od1_ok_s0 <|
  b4_09bba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
