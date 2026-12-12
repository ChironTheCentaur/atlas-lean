/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_od4_0 :
    b4_00ababa_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_1 :
    b4_00ababa_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_2 :
    b4_00ababa_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_3 :
    b4_00ababa_odBoxOk 4
      ⟨42, 43, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_4 :
    b4_00ababa_odBoxOk 4
      ⟨43, 44, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_5 :
    b4_00ababa_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_6 :
    b4_00ababa_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_7 :
    b4_00ababa_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_8 :
    b4_00ababa_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_9 :
    b4_00ababa_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_10 :
    b4_00ababa_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_11 :
    b4_00ababa_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_12 :
    b4_00ababa_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_13 :
    b4_00ababa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_14 :
    b4_00ababa_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_15 :
    b4_00ababa_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_16 :
    b4_00ababa_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_17 :
    b4_00ababa_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_18 :
    b4_00ababa_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_19 :
    b4_00ababa_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_20 :
    b4_00ababa_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_21 :
    b4_00ababa_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_22 :
    b4_00ababa_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_23 :
    b4_00ababa_odBoxOk 4
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_24 :
    b4_00ababa_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_25 :
    b4_00ababa_odBoxOk 4
      ⟨196, 197, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_26 :
    b4_00ababa_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_27 :
    b4_00ababa_odBoxOk 4
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_28 :
    b4_00ababa_odBoxOk 4
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_29 :
    b4_00ababa_odBoxOk 4
      ⟨200, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_30 :
    b4_00ababa_odBoxOk 4
      ⟨201, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_31 :
    b4_00ababa_odBoxOk 4
      ⟨203, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_32 :
    b4_00ababa_odBoxOk 4
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_33 :
    b4_00ababa_odBoxOk 4
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_34 :
    b4_00ababa_odBoxOk 4
      ⟨209, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_35 :
    b4_00ababa_odBoxOk 4
      ⟨211, 213, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_36 :
    b4_00ababa_odBoxOk 4
      ⟨213, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_37 :
    b4_00ababa_odBoxOk 4
      ⟨217, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_38 :
    b4_00ababa_odBoxOk 4
      ⟨221, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_39 :
    b4_00ababa_odBoxOk 4
      ⟨225, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_40 :
    b4_00ababa_odBoxOk 4
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_41 :
    b4_00ababa_odBoxOk 4
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_42 :
    b4_00ababa_odBoxOk 4
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_43 :
    b4_00ababa_odBoxOk 4
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_44 :
    b4_00ababa_odBoxOk 4
      ⟨245, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_45 :
    b4_00ababa_odBoxOk 4
      ⟨249, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_46 :
    b4_00ababa_odBoxOk 4
      ⟨253, 257, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_47 :
    b4_00ababa_odBoxOk 4
      ⟨257, 265, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_48 :
    b4_00ababa_odBoxOk 4
      ⟨265, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_49 :
    b4_00ababa_odBoxOk 4
      ⟨273, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_50 :
    b4_00ababa_odBoxOk 4
      ⟨281, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_51 :
    b4_00ababa_odBoxOk 4
      ⟨289, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_52 :
    b4_00ababa_odBoxOk 4
      ⟨297, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_53 :
    b4_00ababa_odBoxOk 4
      ⟨305, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_54 :
    b4_00ababa_odBoxOk 4
      ⟨313, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_55 :
    b4_00ababa_odBoxOk 4
      ⟨321, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_56 :
    b4_00ababa_odBoxOk 4
      ⟨329, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_57 :
    b4_00ababa_odBoxOk 4
      ⟨337, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_58 :
    b4_00ababa_odBoxOk 4
      ⟨345, 353, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_59 :
    b4_00ababa_odBoxOk 4
      ⟨353, 361, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_60 :
    b4_00ababa_odBoxOk 4
      ⟨361, 369, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_61 :
    b4_00ababa_odBoxOk 4
      ⟨369, 377, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_62 :
    b4_00ababa_odBoxOk 4
      ⟨377, 385, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_63 :
    b4_00ababa_odBoxOk 4
      ⟨385, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_64 :
    b4_00ababa_odBoxOk 4
      ⟨401, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_65 :
    b4_00ababa_odBoxOk 4
      ⟨417, 433, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_66 :
    b4_00ababa_odBoxOk 4
      ⟨433, 449, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_67 :
    b4_00ababa_odBoxOk 4
      ⟨449, 465, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_68 :
    b4_00ababa_odBoxOk 4
      ⟨465, 481, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_69 :
    b4_00ababa_odBoxOk 4
      ⟨481, 497, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_70 :
    b4_00ababa_odBoxOk 4
      ⟨497, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_71 :
    b4_00ababa_odBoxOk 4
      ⟨513, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_72 :
    b4_00ababa_odBoxOk 4
      ⟨529, 545, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_73 :
    b4_00ababa_odBoxOk 4
      ⟨545, 577, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_74 :
    b4_00ababa_odBoxOk 4
      ⟨577, 609, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_75 :
    b4_00ababa_odBoxOk 4
      ⟨609, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_76 :
    b4_00ababa_odBoxOk 4
      ⟨641, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_77 :
    b4_00ababa_odBoxOk 4
      ⟨673, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_78 :
    b4_00ababa_odBoxOk 4
      ⟨705, 737, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_79 :
    b4_00ababa_odBoxOk 4
      ⟨737, 769, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_80 :
    b4_00ababa_odBoxOk 4
      ⟨769, 801, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_81 :
    b4_00ababa_odBoxOk 4
      ⟨801, 865, 32, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_82 :
    b4_00ababa_odBoxOk 4
      ⟨865, 929, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_83 :
    b4_00ababa_odBoxOk 4
      ⟨929, 993, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_84 :
    b4_00ababa_odBoxOk 4
      ⟨993, 1057, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_85 :
    b4_00ababa_odBoxOk 4
      ⟨1057, 1121, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_86 :
    b4_00ababa_odBoxOk 4
      ⟨1121, 1185, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_87 :
    b4_00ababa_odBoxOk 4
      ⟨1185, 1249, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_88 :
    b4_00ababa_odBoxOk 4
      ⟨1249, 1313, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_89 :
    b4_00ababa_odBoxOk 4
      ⟨1313, 1377, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_90 :
    b4_00ababa_odBoxOk 4
      ⟨1377, 1505, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_91 :
    b4_00ababa_odBoxOk 4
      ⟨1505, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 4
      48 1
      361 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 4
      48 1
      5 1 (b4_00ababa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_59 <|
  hr
private theorem b4_00ababa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 4
      48 1
      361 32 b4_00ababa_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od4_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 4
      48 1
      5 1 b4_00ababa_od4_boxes = true :=
  b4_00ababa_od4_ok_s0 <|
  b4_00ababa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
