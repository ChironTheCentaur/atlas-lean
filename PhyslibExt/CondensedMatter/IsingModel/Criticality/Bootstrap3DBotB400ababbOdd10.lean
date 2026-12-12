/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore

/-!
# Mixed Odd Chunk 10 for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..11]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od10_0 :
    b4_00ababb_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_1 :
    b4_00ababb_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_2 :
    b4_00ababb_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_3 :
    b4_00ababb_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_4 :
    b4_00ababb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_5 :
    b4_00ababb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_6 :
    b4_00ababb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_7 :
    b4_00ababb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_8 :
    b4_00ababb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_9 :
    b4_00ababb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_10 :
    b4_00ababb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_11 :
    b4_00ababb_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_12 :
    b4_00ababb_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_13 :
    b4_00ababb_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_14 :
    b4_00ababb_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_15 :
    b4_00ababb_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_16 :
    b4_00ababb_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_17 :
    b4_00ababb_odBoxOk 10
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_18 :
    b4_00ababb_odBoxOk 10
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_19 :
    b4_00ababb_odBoxOk 10
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_20 :
    b4_00ababb_odBoxOk 10
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_21 :
    b4_00ababb_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_22 :
    b4_00ababb_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_23 :
    b4_00ababb_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_24 :
    b4_00ababb_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_25 :
    b4_00ababb_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_26 :
    b4_00ababb_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_27 :
    b4_00ababb_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_28 :
    b4_00ababb_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_29 :
    b4_00ababb_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_30 :
    b4_00ababb_odBoxOk 10
      ⟨64, 65, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_31 :
    b4_00ababb_odBoxOk 10
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_32 :
    b4_00ababb_odBoxOk 10
      ⟨66, 67, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_33 :
    b4_00ababb_odBoxOk 10
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_34 :
    b4_00ababb_odBoxOk 10
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_35 :
    b4_00ababb_odBoxOk 10
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_36 :
    b4_00ababb_odBoxOk 10
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_37 :
    b4_00ababb_odBoxOk 10
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_38 :
    b4_00ababb_odBoxOk 10
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_39 :
    b4_00ababb_odBoxOk 10
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_40 :
    b4_00ababb_odBoxOk 10
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_41 :
    b4_00ababb_odBoxOk 10
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_42 :
    b4_00ababb_odBoxOk 10
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_43 :
    b4_00ababb_odBoxOk 10
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_44 :
    b4_00ababb_odBoxOk 10
      ⟨40, 41, 2, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_45 :
    b4_00ababb_odBoxOk 10
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_46 :
    b4_00ababb_odBoxOk 10
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_47 :
    b4_00ababb_odBoxOk 10
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_48 :
    b4_00ababb_odBoxOk 10
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_49 :
    b4_00ababb_odBoxOk 10
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_50 :
    b4_00ababb_odBoxOk 10
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_51 :
    b4_00ababb_odBoxOk 10
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_52 :
    b4_00ababb_odBoxOk 10
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_53 :
    b4_00ababb_odBoxOk 10
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_54 :
    b4_00ababb_odBoxOk 10
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_55 :
    b4_00ababb_odBoxOk 10
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_56 :
    b4_00ababb_odBoxOk 10
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_57 :
    b4_00ababb_odBoxOk 10
      ⟨53, 54, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_58 :
    b4_00ababb_odBoxOk 10
      ⟨54, 55, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_59 :
    b4_00ababb_odBoxOk 10
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_60 :
    b4_00ababb_odBoxOk 10
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_61 :
    b4_00ababb_odBoxOk 10
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_62 :
    b4_00ababb_odBoxOk 10
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_63 :
    b4_00ababb_odBoxOk 10
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_64 :
    b4_00ababb_odBoxOk 10
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_65 :
    b4_00ababb_odBoxOk 10
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_66 :
    b4_00ababb_odBoxOk 10
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_67 :
    b4_00ababb_odBoxOk 10
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_68 :
    b4_00ababb_odBoxOk 10
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_69 :
    b4_00ababb_odBoxOk 10
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_70 :
    b4_00ababb_odBoxOk 10
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_71 :
    b4_00ababb_odBoxOk 10
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_72 :
    b4_00ababb_odBoxOk 10
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_73 :
    b4_00ababb_odBoxOk 10
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_74 :
    b4_00ababb_odBoxOk 10
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_75 :
    b4_00ababb_odBoxOk 10
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od10_76 :
    b4_00ababb_odBoxOk 10
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 10
      48 1 11 1 b4_00ababb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od10_76 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od11_0 :
    b4_00ababb_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_1 :
    b4_00ababb_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_2 :
    b4_00ababb_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_3 :
    b4_00ababb_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_4 :
    b4_00ababb_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_5 :
    b4_00ababb_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_6 :
    b4_00ababb_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_7 :
    b4_00ababb_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_8 :
    b4_00ababb_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_9 :
    b4_00ababb_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_10 :
    b4_00ababb_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_11 :
    b4_00ababb_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_12 :
    b4_00ababb_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_13 :
    b4_00ababb_odBoxOk 11
      ⟨109, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_14 :
    b4_00ababb_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_15 :
    b4_00ababb_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_16 :
    b4_00ababb_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_17 :
    b4_00ababb_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_18 :
    b4_00ababb_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_19 :
    b4_00ababb_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_20 :
    b4_00ababb_odBoxOk 11
      ⟨123, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_21 :
    b4_00ababb_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_22 :
    b4_00ababb_odBoxOk 11
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_23 :
    b4_00ababb_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_24 :
    b4_00ababb_odBoxOk 11
      ⟨133, 137, 8, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_25 :
    b4_00ababb_odBoxOk 11
      ⟨137, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_26 :
    b4_00ababb_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_27 :
    b4_00ababb_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_28 :
    b4_00ababb_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_29 :
    b4_00ababb_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_30 :
    b4_00ababb_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_31 :
    b4_00ababb_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_32 :
    b4_00ababb_odBoxOk 11
      ⟨165, 173, 8, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_33 :
    b4_00ababb_odBoxOk 11
      ⟨173, 181, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_34 :
    b4_00ababb_odBoxOk 11
      ⟨181, 189, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_35 :
    b4_00ababb_odBoxOk 11
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_36 :
    b4_00ababb_odBoxOk 11
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_37 :
    b4_00ababb_odBoxOk 11
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_38 :
    b4_00ababb_odBoxOk 11
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_39 :
    b4_00ababb_odBoxOk 11
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_40 :
    b4_00ababb_odBoxOk 11
      ⟨229, 237, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_41 :
    b4_00ababb_odBoxOk 11
      ⟨237, 253, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_42 :
    b4_00ababb_odBoxOk 11
      ⟨253, 269, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_43 :
    b4_00ababb_odBoxOk 11
      ⟨269, 285, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_44 :
    b4_00ababb_odBoxOk 11
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_45 :
    b4_00ababb_odBoxOk 11
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_46 :
    b4_00ababb_odBoxOk 11
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_47 :
    b4_00ababb_odBoxOk 11
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_48 :
    b4_00ababb_odBoxOk 11
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od11_49 :
    b4_00ababb_odBoxOk 11
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00ababb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 11
      48 1 12 1 b4_00ababb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od11_49 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
