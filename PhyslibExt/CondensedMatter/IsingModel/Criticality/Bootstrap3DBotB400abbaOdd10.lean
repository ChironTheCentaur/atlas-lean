/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abbaCore

/-!
# Mixed Odd Chunk 10 for `[0.5177,0.51805]x[1.32125,1.3225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `b4_00abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00abba_od10_0 :
    b4_00abba_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_1 :
    b4_00abba_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_2 :
    b4_00abba_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_3 :
    b4_00abba_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_4 :
    b4_00abba_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_5 :
    b4_00abba_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_6 :
    b4_00abba_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_7 :
    b4_00abba_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_8 :
    b4_00abba_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_9 :
    b4_00abba_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_10 :
    b4_00abba_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_11 :
    b4_00abba_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_12 :
    b4_00abba_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_13 :
    b4_00abba_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_14 :
    b4_00abba_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_15 :
    b4_00abba_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_16 :
    b4_00abba_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_17 :
    b4_00abba_odBoxOk 10
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_18 :
    b4_00abba_odBoxOk 10
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_19 :
    b4_00abba_odBoxOk 10
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_20 :
    b4_00abba_odBoxOk 10
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_21 :
    b4_00abba_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_22 :
    b4_00abba_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_23 :
    b4_00abba_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_24 :
    b4_00abba_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_25 :
    b4_00abba_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_26 :
    b4_00abba_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_27 :
    b4_00abba_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_28 :
    b4_00abba_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_29 :
    b4_00abba_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_30 :
    b4_00abba_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_31 :
    b4_00abba_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_32 :
    b4_00abba_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_33 :
    b4_00abba_odBoxOk 10
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_34 :
    b4_00abba_odBoxOk 10
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_35 :
    b4_00abba_odBoxOk 10
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_36 :
    b4_00abba_odBoxOk 10
      ⟨70, 71, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_37 :
    b4_00abba_odBoxOk 10
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_38 :
    b4_00abba_odBoxOk 10
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_39 :
    b4_00abba_odBoxOk 10
      ⟨73, 74, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_40 :
    b4_00abba_odBoxOk 10
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_41 :
    b4_00abba_odBoxOk 10
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_42 :
    b4_00abba_odBoxOk 10
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_43 :
    b4_00abba_odBoxOk 10
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_44 :
    b4_00abba_odBoxOk 10
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_45 :
    b4_00abba_odBoxOk 10
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_46 :
    b4_00abba_odBoxOk 10
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_47 :
    b4_00abba_odBoxOk 10
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_48 :
    b4_00abba_odBoxOk 10
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_49 :
    b4_00abba_odBoxOk 10
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_50 :
    b4_00abba_odBoxOk 10
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_51 :
    b4_00abba_odBoxOk 10
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_52 :
    b4_00abba_odBoxOk 10
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_53 :
    b4_00abba_odBoxOk 10
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_54 :
    b4_00abba_odBoxOk 10
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_55 :
    b4_00abba_odBoxOk 10
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_56 :
    b4_00abba_odBoxOk 10
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_57 :
    b4_00abba_odBoxOk 10
      ⟨53, 54, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_58 :
    b4_00abba_odBoxOk 10
      ⟨54, 55, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_59 :
    b4_00abba_odBoxOk 10
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_60 :
    b4_00abba_odBoxOk 10
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_61 :
    b4_00abba_odBoxOk 10
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_62 :
    b4_00abba_odBoxOk 10
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_63 :
    b4_00abba_odBoxOk 10
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_64 :
    b4_00abba_odBoxOk 10
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_65 :
    b4_00abba_odBoxOk 10
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_66 :
    b4_00abba_odBoxOk 10
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_67 :
    b4_00abba_odBoxOk 10
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_68 :
    b4_00abba_odBoxOk 10
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_69 :
    b4_00abba_odBoxOk 10
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_70 :
    b4_00abba_odBoxOk 10
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_71 :
    b4_00abba_odBoxOk 10
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_72 :
    b4_00abba_odBoxOk 10
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_73 :
    b4_00abba_odBoxOk 10
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_74 :
    b4_00abba_odBoxOk 10
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_75 :
    b4_00abba_odBoxOk 10
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abba_od10_76 :
    b4_00abba_odBoxOk 10
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00abba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abba_pPos b4_00abba_pNeg b4_00abba_pPosCol b4_00abba_pNegCol
      10354 10361 26425 26450 20000 10
      48 1 11 1 b4_00abba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abba_od10_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
