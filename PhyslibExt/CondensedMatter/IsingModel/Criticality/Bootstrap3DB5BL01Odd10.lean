/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL01Core

/-!
# Mixed Odd Chunk 10 for `[0.517,0.5177]x[1.384437,1.385375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `b5bl_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_01_od10_0 :
    b5bl_01_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_1 :
    b5bl_01_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_2 :
    b5bl_01_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_3 :
    b5bl_01_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_4 :
    b5bl_01_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_5 :
    b5bl_01_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_6 :
    b5bl_01_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_7 :
    b5bl_01_odBoxOk 10
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_8 :
    b5bl_01_odBoxOk 10
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_9 :
    b5bl_01_odBoxOk 10
      ⟨97, 98, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_10 :
    b5bl_01_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_11 :
    b5bl_01_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_12 :
    b5bl_01_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_13 :
    b5bl_01_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_14 :
    b5bl_01_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_15 :
    b5bl_01_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_16 :
    b5bl_01_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_17 :
    b5bl_01_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_18 :
    b5bl_01_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_19 :
    b5bl_01_odBoxOk 10
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_20 :
    b5bl_01_odBoxOk 10
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_21 :
    b5bl_01_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_22 :
    b5bl_01_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_23 :
    b5bl_01_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_24 :
    b5bl_01_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_25 :
    b5bl_01_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_26 :
    b5bl_01_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_27 :
    b5bl_01_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_28 :
    b5bl_01_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_29 :
    b5bl_01_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_30 :
    b5bl_01_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_31 :
    b5bl_01_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_32 :
    b5bl_01_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_33 :
    b5bl_01_odBoxOk 10
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_34 :
    b5bl_01_odBoxOk 10
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_35 :
    b5bl_01_odBoxOk 10
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_36 :
    b5bl_01_odBoxOk 10
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_37 :
    b5bl_01_odBoxOk 10
      ⟨71, 72, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_38 :
    b5bl_01_odBoxOk 10
      ⟨72, 73, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_39 :
    b5bl_01_odBoxOk 10
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_40 :
    b5bl_01_odBoxOk 10
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_41 :
    b5bl_01_odBoxOk 10
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_42 :
    b5bl_01_odBoxOk 10
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_43 :
    b5bl_01_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_44 :
    b5bl_01_odBoxOk 10
      ⟨83, 85, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_45 :
    b5bl_01_odBoxOk 10
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_46 :
    b5bl_01_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_47 :
    b5bl_01_odBoxOk 10
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_48 :
    b5bl_01_odBoxOk 10
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_49 :
    b5bl_01_odBoxOk 10
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_50 :
    b5bl_01_odBoxOk 10
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_51 :
    b5bl_01_odBoxOk 10
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_52 :
    b5bl_01_odBoxOk 10
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_53 :
    b5bl_01_odBoxOk 10
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_54 :
    b5bl_01_odBoxOk 10
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_55 :
    b5bl_01_odBoxOk 10
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_56 :
    b5bl_01_odBoxOk 10
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_57 :
    b5bl_01_odBoxOk 10
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_58 :
    b5bl_01_odBoxOk 10
      ⟨111, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_59 :
    b5bl_01_odBoxOk 10
      ⟨113, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_60 :
    b5bl_01_odBoxOk 10
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_61 :
    b5bl_01_odBoxOk 10
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_62 :
    b5bl_01_odBoxOk 10
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_63 :
    b5bl_01_odBoxOk 10
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_64 :
    b5bl_01_odBoxOk 10
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_65 :
    b5bl_01_odBoxOk 10
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_66 :
    b5bl_01_odBoxOk 10
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_67 :
    b5bl_01_odBoxOk 10
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_68 :
    b5bl_01_odBoxOk 10
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_69 :
    b5bl_01_odBoxOk 10
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_70 :
    b5bl_01_odBoxOk 10
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_71 :
    b5bl_01_odBoxOk 10
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_72 :
    b5bl_01_odBoxOk 10
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_73 :
    b5bl_01_odBoxOk 10
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_74 :
    b5bl_01_odBoxOk 10
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_75 :
    b5bl_01_odBoxOk 10
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_76 :
    b5bl_01_odBoxOk 10
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_01_od10_77 :
    b5bl_01_odBoxOk 10
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b5bl_01_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_01_pPos b5bl_01_pNeg b5bl_01_pPosCol b5bl_01_pNegCol
      41360 41416 110755 110830 80000 10
      48 1 11 1 b5bl_01_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_01_od10_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
