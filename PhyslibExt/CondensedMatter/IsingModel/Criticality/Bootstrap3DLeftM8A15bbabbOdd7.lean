/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A15bbabbCore

/-!
# Mixed Odd Chunk 7 for `[0.51525,0.5155]x[1.279375,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m8a_15bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_15bbabb_od7_0 :
    m8a_15bbabb_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_1 :
    m8a_15bbabb_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_2 :
    m8a_15bbabb_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_3 :
    m8a_15bbabb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_4 :
    m8a_15bbabb_odBoxOk 7
      ⟨135, 136, 16, 40, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_5 :
    m8a_15bbabb_odBoxOk 7
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_6 :
    m8a_15bbabb_odBoxOk 7
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_7 :
    m8a_15bbabb_odBoxOk 7
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_8 :
    m8a_15bbabb_odBoxOk 7
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_9 :
    m8a_15bbabb_odBoxOk 7
      ⟨70, 71, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_10 :
    m8a_15bbabb_odBoxOk 7
      ⟨71, 72, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_11 :
    m8a_15bbabb_odBoxOk 7
      ⟨72, 73, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_12 :
    m8a_15bbabb_odBoxOk 7
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_13 :
    m8a_15bbabb_odBoxOk 7
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_14 :
    m8a_15bbabb_odBoxOk 7
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_15 :
    m8a_15bbabb_odBoxOk 7
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_16 :
    m8a_15bbabb_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_17 :
    m8a_15bbabb_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_18 :
    m8a_15bbabb_odBoxOk 7
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_19 :
    m8a_15bbabb_odBoxOk 7
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_20 :
    m8a_15bbabb_odBoxOk 7
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_21 :
    m8a_15bbabb_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_22 :
    m8a_15bbabb_odBoxOk 7
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_23 :
    m8a_15bbabb_odBoxOk 7
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_24 :
    m8a_15bbabb_odBoxOk 7
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_25 :
    m8a_15bbabb_odBoxOk 7
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_26 :
    m8a_15bbabb_odBoxOk 7
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_27 :
    m8a_15bbabb_odBoxOk 7
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_28 :
    m8a_15bbabb_odBoxOk 7
      ⟨89, 90, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_29 :
    m8a_15bbabb_odBoxOk 7
      ⟨45, 46, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_30 :
    m8a_15bbabb_odBoxOk 7
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_31 :
    m8a_15bbabb_odBoxOk 7
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_32 :
    m8a_15bbabb_odBoxOk 7
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_33 :
    m8a_15bbabb_odBoxOk 7
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_34 :
    m8a_15bbabb_odBoxOk 7
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_35 :
    m8a_15bbabb_odBoxOk 7
      ⟨51, 52, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_36 :
    m8a_15bbabb_odBoxOk 7
      ⟨52, 53, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_37 :
    m8a_15bbabb_odBoxOk 7
      ⟨53, 54, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_38 :
    m8a_15bbabb_odBoxOk 7
      ⟨54, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_39 :
    m8a_15bbabb_odBoxOk 7
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_40 :
    m8a_15bbabb_odBoxOk 7
      ⟨56, 57, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_41 :
    m8a_15bbabb_odBoxOk 7
      ⟨57, 58, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_42 :
    m8a_15bbabb_odBoxOk 7
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_43 :
    m8a_15bbabb_odBoxOk 7
      ⟨59, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_44 :
    m8a_15bbabb_odBoxOk 7
      ⟨61, 63, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_45 :
    m8a_15bbabb_odBoxOk 7
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_46 :
    m8a_15bbabb_odBoxOk 7
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_47 :
    m8a_15bbabb_odBoxOk 7
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_48 :
    m8a_15bbabb_odBoxOk 7
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_49 :
    m8a_15bbabb_odBoxOk 7
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_50 :
    m8a_15bbabb_odBoxOk 7
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_51 :
    m8a_15bbabb_odBoxOk 7
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_52 :
    m8a_15bbabb_odBoxOk 7
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_53 :
    m8a_15bbabb_odBoxOk 7
      ⟨79, 81, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_54 :
    m8a_15bbabb_odBoxOk 7
      ⟨81, 83, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_55 :
    m8a_15bbabb_odBoxOk 7
      ⟨83, 85, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_56 :
    m8a_15bbabb_odBoxOk 7
      ⟨85, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_57 :
    m8a_15bbabb_odBoxOk 7
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_58 :
    m8a_15bbabb_odBoxOk 7
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_59 :
    m8a_15bbabb_odBoxOk 7
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_60 :
    m8a_15bbabb_odBoxOk 7
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_61 :
    m8a_15bbabb_odBoxOk 7
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_62 :
    m8a_15bbabb_odBoxOk 7
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_63 :
    m8a_15bbabb_odBoxOk 7
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_64 :
    m8a_15bbabb_odBoxOk 7
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_65 :
    m8a_15bbabb_odBoxOk 7
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_66 :
    m8a_15bbabb_odBoxOk 7
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_67 :
    m8a_15bbabb_odBoxOk 7
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_68 :
    m8a_15bbabb_odBoxOk 7
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_69 :
    m8a_15bbabb_odBoxOk 7
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_70 :
    m8a_15bbabb_odBoxOk 7
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_71 :
    m8a_15bbabb_odBoxOk 7
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_72 :
    m8a_15bbabb_odBoxOk 7
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_73 :
    m8a_15bbabb_odBoxOk 7
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_74 :
    m8a_15bbabb_odBoxOk 7
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_15bbabb_od7_75 :
    m8a_15bbabb_odBoxOk 7
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m8a_15bbabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_15bbabb_pPos m8a_15bbabb_pNeg m8a_15bbabb_pPosCol m8a_15bbabb_pNegCol
      4122 4124 10235 10240 8000 7
      48 1 8 1 m8a_15bbabb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_15bbabb_od7_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
