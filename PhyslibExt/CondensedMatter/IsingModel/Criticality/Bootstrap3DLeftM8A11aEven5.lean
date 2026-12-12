/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A11aCore

/-!
# Mixed Even Chunk 5 for `[0.515,0.516]x[1.255,1.2575]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m8a_11a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_11a_ev10_0 :
    m8a_11a_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_1 :
    m8a_11a_evBoxOk 10 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_2 :
    m8a_11a_evBoxOk 10 ⟨89, 90, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_3 :
    m8a_11a_evBoxOk 10 ⟨90, 91, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_4 :
    m8a_11a_evBoxOk 10 ⟨91, 92, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_5 :
    m8a_11a_evBoxOk 10 ⟨92, 93, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_6 :
    m8a_11a_evBoxOk 10 ⟨93, 94, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_7 :
    m8a_11a_evBoxOk 10 ⟨94, 95, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_8 :
    m8a_11a_evBoxOk 10 ⟨95, 96, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_9 :
    m8a_11a_evBoxOk 10 ⟨96, 97, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_10 :
    m8a_11a_evBoxOk 10 ⟨97, 98, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_11 :
    m8a_11a_evBoxOk 10 ⟨98, 99, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_12 :
    m8a_11a_evBoxOk 10 ⟨99, 100, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_13 :
    m8a_11a_evBoxOk 10 ⟨100, 101, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_14 :
    m8a_11a_evBoxOk 10 ⟨101, 102, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_15 :
    m8a_11a_evBoxOk 10 ⟨102, 103, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_16 :
    m8a_11a_evBoxOk 10 ⟨103, 104, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_17 :
    m8a_11a_evBoxOk 10 ⟨104, 105, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_18 :
    m8a_11a_evBoxOk 10 ⟨105, 106, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_19 :
    m8a_11a_evBoxOk 10 ⟨106, 107, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_20 :
    m8a_11a_evBoxOk 10 ⟨107, 108, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_21 :
    m8a_11a_evBoxOk 10 ⟨54, 55, 4, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_22 :
    m8a_11a_evBoxOk 10 ⟨55, 56, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_23 :
    m8a_11a_evBoxOk 10 ⟨56, 57, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_24 :
    m8a_11a_evBoxOk 10 ⟨57, 58, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_25 :
    m8a_11a_evBoxOk 10 ⟨58, 59, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_26 :
    m8a_11a_evBoxOk 10 ⟨59, 60, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_27 :
    m8a_11a_evBoxOk 10 ⟨60, 61, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_28 :
    m8a_11a_evBoxOk 10 ⟨61, 62, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_29 :
    m8a_11a_evBoxOk 10 ⟨62, 63, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_30 :
    m8a_11a_evBoxOk 10 ⟨63, 64, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_31 :
    m8a_11a_evBoxOk 10 ⟨64, 65, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_32 :
    m8a_11a_evBoxOk 10 ⟨65, 66, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_33 :
    m8a_11a_evBoxOk 10 ⟨66, 67, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_34 :
    m8a_11a_evBoxOk 10 ⟨67, 68, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_35 :
    m8a_11a_evBoxOk 10 ⟨68, 69, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_36 :
    m8a_11a_evBoxOk 10 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_37 :
    m8a_11a_evBoxOk 10 ⟨70, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_38 :
    m8a_11a_evBoxOk 10 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_39 :
    m8a_11a_evBoxOk 10 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_40 :
    m8a_11a_evBoxOk 10 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_41 :
    m8a_11a_evBoxOk 10 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_42 :
    m8a_11a_evBoxOk 10 ⟨75, 76, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_43 :
    m8a_11a_evBoxOk 10 ⟨76, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_44 :
    m8a_11a_evBoxOk 10 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_45 :
    m8a_11a_evBoxOk 10 ⟨78, 79, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_46 :
    m8a_11a_evBoxOk 10 ⟨79, 80, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_47 :
    m8a_11a_evBoxOk 10 ⟨40, 41, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_48 :
    m8a_11a_evBoxOk 10 ⟨41, 42, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_49 :
    m8a_11a_evBoxOk 10 ⟨42, 43, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_50 :
    m8a_11a_evBoxOk 10 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_51 :
    m8a_11a_evBoxOk 10 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_52 :
    m8a_11a_evBoxOk 10 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_53 :
    m8a_11a_evBoxOk 10 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_54 :
    m8a_11a_evBoxOk 10 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_55 :
    m8a_11a_evBoxOk 10 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_56 :
    m8a_11a_evBoxOk 10 ⟨49, 50, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_57 :
    m8a_11a_evBoxOk 10 ⟨50, 51, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_58 :
    m8a_11a_evBoxOk 10 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_59 :
    m8a_11a_evBoxOk 10 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_60 :
    m8a_11a_evBoxOk 10 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_61 :
    m8a_11a_evBoxOk 10 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_62 :
    m8a_11a_evBoxOk 10 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_63 :
    m8a_11a_evBoxOk 10 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_64 :
    m8a_11a_evBoxOk 10 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_65 :
    m8a_11a_evBoxOk 10 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_66 :
    m8a_11a_evBoxOk 10 ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_67 :
    m8a_11a_evBoxOk 10 ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_68 :
    m8a_11a_evBoxOk 10 ⟨63, 65, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_69 :
    m8a_11a_evBoxOk 10 ⟨65, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_70 :
    m8a_11a_evBoxOk 10 ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_71 :
    m8a_11a_evBoxOk 10 ⟨69, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_72 :
    m8a_11a_evBoxOk 10 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_73 :
    m8a_11a_evBoxOk 10 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_74 :
    m8a_11a_evBoxOk 10 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_75 :
    m8a_11a_evBoxOk 10 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_76 :
    m8a_11a_evBoxOk 10 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_77 :
    m8a_11a_evBoxOk 10 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_78 :
    m8a_11a_evBoxOk 10 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_79 :
    m8a_11a_evBoxOk 10 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_80 :
    m8a_11a_evBoxOk 10 ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_81 :
    m8a_11a_evBoxOk 10 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_82 :
    m8a_11a_evBoxOk 10 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_83 :
    m8a_11a_evBoxOk 10 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_11a_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11a_m11 m8a_11a_m12 m8a_11a_m22
      m8a_11a_m11Col m8a_11a_m12Col m8a_11a_m22Col
      m8a_11a_hsI m8a_11a_hσI m8a_11a_heI
      10 48 1
      53 2 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11a_m11 m8a_11a_m12 m8a_11a_m22
      m8a_11a_m11Col m8a_11a_m12Col m8a_11a_m22Col
      m8a_11a_hsI m8a_11a_hσI m8a_11a_heI
      10 48 1
      11 1 (m8a_11a_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_59 <|
  hr
private theorem m8a_11a_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11a_m11 m8a_11a_m12 m8a_11a_m22
      m8a_11a_m11Col m8a_11a_m12Col m8a_11a_m22Col
      m8a_11a_hsI m8a_11a_hσI m8a_11a_heI
      10 48 1
      53 2 m8a_11a_ev10_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_11a_ev10_83 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_11a_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_11a_m11 m8a_11a_m12 m8a_11a_m22
      m8a_11a_m11Col m8a_11a_m12Col m8a_11a_m22Col
      m8a_11a_hsI m8a_11a_hσI m8a_11a_heI
      10 48 1
      11 1 m8a_11a_ev10_boxes = true :=
  m8a_11a_ev10_ok_s0 <|
  m8a_11a_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
