/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbdCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5015, 0.5030] x [1.084375, 1.0900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1Hi03bbbd` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03bbbd_ev4_0 :
    lm1Hi03bbbd_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_1 :
    lm1Hi03bbbd_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_2 :
    lm1Hi03bbbd_evBoxOk 4 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_3 :
    lm1Hi03bbbd_evBoxOk 4 ⟨83, 85, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_4 :
    lm1Hi03bbbd_evBoxOk 4 ⟨85, 87, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_5 :
    lm1Hi03bbbd_evBoxOk 4 ⟨87, 88, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_6 :
    lm1Hi03bbbd_evBoxOk 4 ⟨88, 89, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_7 :
    lm1Hi03bbbd_evBoxOk 4 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_8 :
    lm1Hi03bbbd_evBoxOk 4 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_9 :
    lm1Hi03bbbd_evBoxOk 4 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_10 :
    lm1Hi03bbbd_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_11 :
    lm1Hi03bbbd_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_12 :
    lm1Hi03bbbd_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_13 :
    lm1Hi03bbbd_evBoxOk 4 ⟨95, 96, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_14 :
    lm1Hi03bbbd_evBoxOk 4 ⟨96, 97, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_15 :
    lm1Hi03bbbd_evBoxOk 4 ⟨97, 98, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_16 :
    lm1Hi03bbbd_evBoxOk 4 ⟨98, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_17 :
    lm1Hi03bbbd_evBoxOk 4 ⟨99, 100, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_18 :
    lm1Hi03bbbd_evBoxOk 4 ⟨100, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_19 :
    lm1Hi03bbbd_evBoxOk 4 ⟨101, 102, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_20 :
    lm1Hi03bbbd_evBoxOk 4 ⟨102, 103, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_21 :
    lm1Hi03bbbd_evBoxOk 4 ⟨103, 104, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_22 :
    lm1Hi03bbbd_evBoxOk 4 ⟨104, 105, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_23 :
    lm1Hi03bbbd_evBoxOk 4 ⟨105, 106, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_24 :
    lm1Hi03bbbd_evBoxOk 4 ⟨212, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_25 :
    lm1Hi03bbbd_evBoxOk 4 ⟨213, 214, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_26 :
    lm1Hi03bbbd_evBoxOk 4 ⟨214, 215, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_27 :
    lm1Hi03bbbd_evBoxOk 4 ⟨215, 216, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_28 :
    lm1Hi03bbbd_evBoxOk 4 ⟨216, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_29 :
    lm1Hi03bbbd_evBoxOk 4 ⟨217, 218, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_30 :
    lm1Hi03bbbd_evBoxOk 4 ⟨218, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_31 :
    lm1Hi03bbbd_evBoxOk 4 ⟨219, 220, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_32 :
    lm1Hi03bbbd_evBoxOk 4 ⟨220, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_33 :
    lm1Hi03bbbd_evBoxOk 4 ⟨221, 222, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_34 :
    lm1Hi03bbbd_evBoxOk 4 ⟨111, 112, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_35 :
    lm1Hi03bbbd_evBoxOk 4 ⟨112, 113, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_36 :
    lm1Hi03bbbd_evBoxOk 4 ⟨113, 114, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_37 :
    lm1Hi03bbbd_evBoxOk 4 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_38 :
    lm1Hi03bbbd_evBoxOk 4 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_39 :
    lm1Hi03bbbd_evBoxOk 4 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_40 :
    lm1Hi03bbbd_evBoxOk 4 ⟨117, 118, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_41 :
    lm1Hi03bbbd_evBoxOk 4 ⟨59, 60, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_42 :
    lm1Hi03bbbd_evBoxOk 4 ⟨60, 61, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_43 :
    lm1Hi03bbbd_evBoxOk 4 ⟨61, 62, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_44 :
    lm1Hi03bbbd_evBoxOk 4 ⟨62, 63, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_45 :
    lm1Hi03bbbd_evBoxOk 4 ⟨63, 64, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_46 :
    lm1Hi03bbbd_evBoxOk 4 ⟨64, 65, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_47 :
    lm1Hi03bbbd_evBoxOk 4 ⟨65, 66, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_48 :
    lm1Hi03bbbd_evBoxOk 4 ⟨33, 34, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_49 :
    lm1Hi03bbbd_evBoxOk 4 ⟨34, 35, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_50 :
    lm1Hi03bbbd_evBoxOk 4 ⟨35, 36, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_51 :
    lm1Hi03bbbd_evBoxOk 4 ⟨36, 37, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_52 :
    lm1Hi03bbbd_evBoxOk 4 ⟨37, 38, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_53 :
    lm1Hi03bbbd_evBoxOk 4 ⟨38, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_54 :
    lm1Hi03bbbd_evBoxOk 4 ⟨39, 40, 4, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_55 :
    lm1Hi03bbbd_evBoxOk 4 ⟨40, 41, 4, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_56 :
    lm1Hi03bbbd_evBoxOk 4 ⟨41, 43, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_57 :
    lm1Hi03bbbd_evBoxOk 4 ⟨43, 45, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_58 :
    lm1Hi03bbbd_evBoxOk 4 ⟨45, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_59 :
    lm1Hi03bbbd_evBoxOk 4 ⟨47, 49, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_60 :
    lm1Hi03bbbd_evBoxOk 4 ⟨49, 51, 4, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_61 :
    lm1Hi03bbbd_evBoxOk 4 ⟨51, 53, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_62 :
    lm1Hi03bbbd_evBoxOk 4 ⟨53, 55, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_63 :
    lm1Hi03bbbd_evBoxOk 4 ⟨55, 57, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_64 :
    lm1Hi03bbbd_evBoxOk 4 ⟨57, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_65 :
    lm1Hi03bbbd_evBoxOk 4 ⟨61, 65, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_66 :
    lm1Hi03bbbd_evBoxOk 4 ⟨65, 69, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_67 :
    lm1Hi03bbbd_evBoxOk 4 ⟨69, 73, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_68 :
    lm1Hi03bbbd_evBoxOk 4 ⟨73, 77, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_69 :
    lm1Hi03bbbd_evBoxOk 4 ⟨77, 81, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_70 :
    lm1Hi03bbbd_evBoxOk 4 ⟨81, 85, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_71 :
    lm1Hi03bbbd_evBoxOk 4 ⟨85, 89, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_72 :
    lm1Hi03bbbd_evBoxOk 4 ⟨89, 93, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_73 :
    lm1Hi03bbbd_evBoxOk 4 ⟨93, 101, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_74 :
    lm1Hi03bbbd_evBoxOk 4 ⟨101, 109, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_75 :
    lm1Hi03bbbd_evBoxOk 4 ⟨109, 117, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_76 :
    lm1Hi03bbbd_evBoxOk 4 ⟨117, 125, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_77 :
    lm1Hi03bbbd_evBoxOk 4 ⟨125, 133, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_78 :
    lm1Hi03bbbd_evBoxOk 4 ⟨133, 141, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_79 :
    lm1Hi03bbbd_evBoxOk 4 ⟨141, 149, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_80 :
    lm1Hi03bbbd_evBoxOk 4 ⟨149, 160, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbd_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbd_m11 lm1Hi03bbbd_m12 lm1Hi03bbbd_m22
      lm1Hi03bbbd_m11Col lm1Hi03bbbd_m12Col lm1Hi03bbbd_m22Col
      lm1Hi03bbbd_hsI lm1Hi03bbbd_hσI lm1Hi03bbbd_heI
      4 40 1
      49 4 rest = true) :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbd_m11 lm1Hi03bbbd_m12 lm1Hi03bbbd_m22
      lm1Hi03bbbd_m11Col lm1Hi03bbbd_m12Col lm1Hi03bbbd_m22Col
      lm1Hi03bbbd_hsI lm1Hi03bbbd_hσI lm1Hi03bbbd_heI
      4 40 1
      5 1 (lm1Hi03bbbd_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_59 <|
  hr
private theorem lm1Hi03bbbd_ev4_ok_last :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbd_m11 lm1Hi03bbbd_m12 lm1Hi03bbbd_m22
      lm1Hi03bbbd_m11Col lm1Hi03bbbd_m12Col lm1Hi03bbbd_m22Col
      lm1Hi03bbbd_hsI lm1Hi03bbbd_hσI lm1Hi03bbbd_heI
      4 40 1
      49 4 lm1Hi03bbbd_ev4_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbd_ev4_80 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm1Hi03bbbd_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbd_m11 lm1Hi03bbbd_m12 lm1Hi03bbbd_m22
      lm1Hi03bbbd_m11Col lm1Hi03bbbd_m12Col lm1Hi03bbbd_m22Col
      lm1Hi03bbbd_hsI lm1Hi03bbbd_hσI lm1Hi03bbbd_heI
      4 40 1
      5 1 lm1Hi03bbbd_ev4_boxes = true :=
  lm1Hi03bbbd_ev4_ok_s0 <|
  lm1Hi03bbbd_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
