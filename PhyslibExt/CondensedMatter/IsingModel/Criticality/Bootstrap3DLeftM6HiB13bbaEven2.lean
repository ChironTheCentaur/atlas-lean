/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13bbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5145, 0.5158] x [1.190625, 1.200000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm6HiB13bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13bba_ev4_0 :
    lm6HiB13bba_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_1 :
    lm6HiB13bba_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_2 :
    lm6HiB13bba_evBoxOk 4 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_3 :
    lm6HiB13bba_evBoxOk 4 ⟨83, 84, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_4 :
    lm6HiB13bba_evBoxOk 4 ⟨84, 85, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_5 :
    lm6HiB13bba_evBoxOk 4 ⟨85, 86, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_6 :
    lm6HiB13bba_evBoxOk 4 ⟨172, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_7 :
    lm6HiB13bba_evBoxOk 4 ⟨173, 174, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_8 :
    lm6HiB13bba_evBoxOk 4 ⟨174, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_9 :
    lm6HiB13bba_evBoxOk 4 ⟨175, 176, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_10 :
    lm6HiB13bba_evBoxOk 4 ⟨176, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_11 :
    lm6HiB13bba_evBoxOk 4 ⟨177, 178, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_12 :
    lm6HiB13bba_evBoxOk 4 ⟨178, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_13 :
    lm6HiB13bba_evBoxOk 4 ⟨179, 180, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_14 :
    lm6HiB13bba_evBoxOk 4 ⟨90, 91, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_15 :
    lm6HiB13bba_evBoxOk 4 ⟨91, 92, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_16 :
    lm6HiB13bba_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_17 :
    lm6HiB13bba_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_18 :
    lm6HiB13bba_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_19 :
    lm6HiB13bba_evBoxOk 4 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_20 :
    lm6HiB13bba_evBoxOk 4 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_21 :
    lm6HiB13bba_evBoxOk 4 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_22 :
    lm6HiB13bba_evBoxOk 4 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_23 :
    lm6HiB13bba_evBoxOk 4 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_24 :
    lm6HiB13bba_evBoxOk 4 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_25 :
    lm6HiB13bba_evBoxOk 4 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_26 :
    lm6HiB13bba_evBoxOk 4 ⟨102, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_27 :
    lm6HiB13bba_evBoxOk 4 ⟨103, 104, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_28 :
    lm6HiB13bba_evBoxOk 4 ⟨104, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_29 :
    lm6HiB13bba_evBoxOk 4 ⟨105, 106, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_30 :
    lm6HiB13bba_evBoxOk 4 ⟨106, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_31 :
    lm6HiB13bba_evBoxOk 4 ⟨107, 108, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_32 :
    lm6HiB13bba_evBoxOk 4 ⟨108, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_33 :
    lm6HiB13bba_evBoxOk 4 ⟨109, 110, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_34 :
    lm6HiB13bba_evBoxOk 4 ⟨110, 111, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_35 :
    lm6HiB13bba_evBoxOk 4 ⟨222, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_36 :
    lm6HiB13bba_evBoxOk 4 ⟨223, 224, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_37 :
    lm6HiB13bba_evBoxOk 4 ⟨224, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_38 :
    lm6HiB13bba_evBoxOk 4 ⟨225, 226, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_39 :
    lm6HiB13bba_evBoxOk 4 ⟨226, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_40 :
    lm6HiB13bba_evBoxOk 4 ⟨227, 228, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_41 :
    lm6HiB13bba_evBoxOk 4 ⟨228, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_42 :
    lm6HiB13bba_evBoxOk 4 ⟨229, 230, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_43 :
    lm6HiB13bba_evBoxOk 4 ⟨115, 116, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_44 :
    lm6HiB13bba_evBoxOk 4 ⟨116, 117, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_45 :
    lm6HiB13bba_evBoxOk 4 ⟨117, 118, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_46 :
    lm6HiB13bba_evBoxOk 4 ⟨118, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_47 :
    lm6HiB13bba_evBoxOk 4 ⟨119, 120, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_48 :
    lm6HiB13bba_evBoxOk 4 ⟨60, 61, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_49 :
    lm6HiB13bba_evBoxOk 4 ⟨61, 62, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_50 :
    lm6HiB13bba_evBoxOk 4 ⟨62, 63, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_51 :
    lm6HiB13bba_evBoxOk 4 ⟨63, 64, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_52 :
    lm6HiB13bba_evBoxOk 4 ⟨64, 65, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_53 :
    lm6HiB13bba_evBoxOk 4 ⟨65, 67, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_54 :
    lm6HiB13bba_evBoxOk 4 ⟨67, 69, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_55 :
    lm6HiB13bba_evBoxOk 4 ⟨69, 71, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_56 :
    lm6HiB13bba_evBoxOk 4 ⟨71, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_57 :
    lm6HiB13bba_evBoxOk 4 ⟨73, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_58 :
    lm6HiB13bba_evBoxOk 4 ⟨75, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_59 :
    lm6HiB13bba_evBoxOk 4 ⟨77, 81, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_60 :
    lm6HiB13bba_evBoxOk 4 ⟨81, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_61 :
    lm6HiB13bba_evBoxOk 4 ⟨85, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_62 :
    lm6HiB13bba_evBoxOk 4 ⟨89, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_63 :
    lm6HiB13bba_evBoxOk 4 ⟨93, 97, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_64 :
    lm6HiB13bba_evBoxOk 4 ⟨97, 101, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_65 :
    lm6HiB13bba_evBoxOk 4 ⟨101, 105, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_66 :
    lm6HiB13bba_evBoxOk 4 ⟨105, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_67 :
    lm6HiB13bba_evBoxOk 4 ⟨113, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_68 :
    lm6HiB13bba_evBoxOk 4 ⟨121, 129, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_69 :
    lm6HiB13bba_evBoxOk 4 ⟨129, 137, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_70 :
    lm6HiB13bba_evBoxOk 4 ⟨137, 145, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_71 :
    lm6HiB13bba_evBoxOk 4 ⟨145, 153, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_72 :
    lm6HiB13bba_evBoxOk 4 ⟨153, 161, 8, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_73 :
    lm6HiB13bba_evBoxOk 4 ⟨161, 177, 8, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_74 :
    lm6HiB13bba_evBoxOk 4 ⟨177, 193, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_75 :
    lm6HiB13bba_evBoxOk 4 ⟨193, 209, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_76 :
    lm6HiB13bba_evBoxOk 4 ⟨209, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_77 :
    lm6HiB13bba_evBoxOk 4 ⟨225, 241, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_78 :
    lm6HiB13bba_evBoxOk 4 ⟨241, 257, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_79 :
    lm6HiB13bba_evBoxOk 4 ⟨257, 273, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_80 :
    lm6HiB13bba_evBoxOk 4 ⟨273, 289, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_81 :
    lm6HiB13bba_evBoxOk 4 ⟨289, 320, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13bba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bba_m11 lm6HiB13bba_m12 lm6HiB13bba_m22
      lm6HiB13bba_m11Col lm6HiB13bba_m12Col lm6HiB13bba_m22Col
      lm6HiB13bba_hsI lm6HiB13bba_hσI lm6HiB13bba_heI
      4 40 1
      81 8 rest = true) :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bba_m11 lm6HiB13bba_m12 lm6HiB13bba_m22
      lm6HiB13bba_m11Col lm6HiB13bba_m12Col lm6HiB13bba_m22Col
      lm6HiB13bba_hsI lm6HiB13bba_hσI lm6HiB13bba_heI
      4 40 1
      5 1 (lm6HiB13bba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_59 <|
  hr
private theorem lm6HiB13bba_ev4_ok_last :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bba_m11 lm6HiB13bba_m12 lm6HiB13bba_m22
      lm6HiB13bba_m11Col lm6HiB13bba_m12Col lm6HiB13bba_m22Col
      lm6HiB13bba_hsI lm6HiB13bba_hσI lm6HiB13bba_heI
      4 40 1
      81 8 lm6HiB13bba_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13bba_ev4_81 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm6HiB13bba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13bba_m11 lm6HiB13bba_m12 lm6HiB13bba_m22
      lm6HiB13bba_m11Col lm6HiB13bba_m12Col lm6HiB13bba_m22Col
      lm6HiB13bba_hsI lm6HiB13bba_hσI lm6HiB13bba_heI
      4 40 1
      5 1 lm6HiB13bba_ev4_boxes = true :=
  lm6HiB13bba_ev4_ok_s0 <|
  lm6HiB13bba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
