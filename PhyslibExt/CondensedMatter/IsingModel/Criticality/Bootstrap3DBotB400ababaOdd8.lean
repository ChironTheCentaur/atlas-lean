/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Odd Chunk 8 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_od8_0 :
    b4_00ababa_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_1 :
    b4_00ababa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_2 :
    b4_00ababa_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_3 :
    b4_00ababa_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_4 :
    b4_00ababa_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_5 :
    b4_00ababa_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_6 :
    b4_00ababa_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_7 :
    b4_00ababa_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_8 :
    b4_00ababa_odBoxOk 8
      ⟨154, 155, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_9 :
    b4_00ababa_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_10 :
    b4_00ababa_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_11 :
    b4_00ababa_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_12 :
    b4_00ababa_odBoxOk 8
      ⟨313, 314, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_13 :
    b4_00ababa_odBoxOk 8
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_14 :
    b4_00ababa_odBoxOk 8
      ⟨315, 316, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_15 :
    b4_00ababa_odBoxOk 8
      ⟨316, 317, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_16 :
    b4_00ababa_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_17 :
    b4_00ababa_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_18 :
    b4_00ababa_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_19 :
    b4_00ababa_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_20 :
    b4_00ababa_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_21 :
    b4_00ababa_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_22 :
    b4_00ababa_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_23 :
    b4_00ababa_odBoxOk 8
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_24 :
    b4_00ababa_odBoxOk 8
      ⟨325, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_25 :
    b4_00ababa_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_26 :
    b4_00ababa_odBoxOk 8
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_27 :
    b4_00ababa_odBoxOk 8
      ⟨331, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_28 :
    b4_00ababa_odBoxOk 8
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_29 :
    b4_00ababa_odBoxOk 8
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_30 :
    b4_00ababa_odBoxOk 8
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_31 :
    b4_00ababa_odBoxOk 8
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_32 :
    b4_00ababa_odBoxOk 8
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_33 :
    b4_00ababa_odBoxOk 8
      ⟨343, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_34 :
    b4_00ababa_odBoxOk 8
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_35 :
    b4_00ababa_odBoxOk 8
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_36 :
    b4_00ababa_odBoxOk 8
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_37 :
    b4_00ababa_odBoxOk 8
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_38 :
    b4_00ababa_odBoxOk 8
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_39 :
    b4_00ababa_odBoxOk 8
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_40 :
    b4_00ababa_odBoxOk 8
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_41 :
    b4_00ababa_odBoxOk 8
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_42 :
    b4_00ababa_odBoxOk 8
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_43 :
    b4_00ababa_odBoxOk 8
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_44 :
    b4_00ababa_odBoxOk 8
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_45 :
    b4_00ababa_odBoxOk 8
      ⟨391, 399, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_46 :
    b4_00ababa_odBoxOk 8
      ⟨399, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_47 :
    b4_00ababa_odBoxOk 8
      ⟨407, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_48 :
    b4_00ababa_odBoxOk 8
      ⟨415, 423, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_49 :
    b4_00ababa_odBoxOk 8
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_50 :
    b4_00ababa_odBoxOk 8
      ⟨431, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_51 :
    b4_00ababa_odBoxOk 8
      ⟨439, 447, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_52 :
    b4_00ababa_odBoxOk 8
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_53 :
    b4_00ababa_odBoxOk 8
      ⟨455, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_54 :
    b4_00ababa_odBoxOk 8
      ⟨463, 471, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_55 :
    b4_00ababa_odBoxOk 8
      ⟨471, 487, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_56 :
    b4_00ababa_odBoxOk 8
      ⟨487, 503, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_57 :
    b4_00ababa_odBoxOk 8
      ⟨503, 519, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_58 :
    b4_00ababa_odBoxOk 8
      ⟨519, 535, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_59 :
    b4_00ababa_odBoxOk 8
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_60 :
    b4_00ababa_odBoxOk 8
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_61 :
    b4_00ababa_odBoxOk 8
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_62 :
    b4_00ababa_odBoxOk 8
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_63 :
    b4_00ababa_odBoxOk 8
      ⟨599, 631, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_64 :
    b4_00ababa_odBoxOk 8
      ⟨631, 663, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_65 :
    b4_00ababa_odBoxOk 8
      ⟨663, 695, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_66 :
    b4_00ababa_odBoxOk 8
      ⟨695, 727, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_67 :
    b4_00ababa_odBoxOk 8
      ⟨727, 759, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_68 :
    b4_00ababa_odBoxOk 8
      ⟨759, 791, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_69 :
    b4_00ababa_odBoxOk 8
      ⟨791, 823, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_70 :
    b4_00ababa_odBoxOk 8
      ⟨823, 855, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_71 :
    b4_00ababa_odBoxOk 8
      ⟨855, 919, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_72 :
    b4_00ababa_odBoxOk 8
      ⟨919, 983, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_73 :
    b4_00ababa_odBoxOk 8
      ⟨983, 1047, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_74 :
    b4_00ababa_odBoxOk 8
      ⟨1047, 1111, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_75 :
    b4_00ababa_odBoxOk 8
      ⟨1111, 1175, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_76 :
    b4_00ababa_odBoxOk 8
      ⟨1175, 1239, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_77 :
    b4_00ababa_odBoxOk 8
      ⟨1239, 1303, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_78 :
    b4_00ababa_odBoxOk 8
      ⟨1303, 1367, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_79 :
    b4_00ababa_odBoxOk 8
      ⟨1367, 1495, 32, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_80 :
    b4_00ababa_odBoxOk 8
      ⟨1495, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 8
      48 1
      551 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 8
      48 1
      9 1 (b4_00ababa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_59 <|
  hr
private theorem b4_00ababa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 8
      48 1
      551 32 b4_00ababa_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_od8_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00ababa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_pPos b4_00ababa_pNeg b4_00ababa_pPosCol b4_00ababa_pNegCol
      20722 20736 52800 52825 40000 8
      48 1
      9 1 b4_00ababa_od8_boxes = true :=
  b4_00ababa_od8_ok_s0 <|
  b4_00ababa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
