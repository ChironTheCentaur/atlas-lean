/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.51675]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m8b_16aabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabaa_od9_0 :
    m8b_16aabaa_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_1 :
    m8b_16aabaa_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_2 :
    m8b_16aabaa_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_3 :
    m8b_16aabaa_odBoxOk 9
      ⟨163, 164, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_4 :
    m8b_16aabaa_odBoxOk 9
      ⟨328, 329, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_5 :
    m8b_16aabaa_odBoxOk 9
      ⟨329, 330, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_6 :
    m8b_16aabaa_odBoxOk 9
      ⟨330, 331, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_7 :
    m8b_16aabaa_odBoxOk 9
      ⟨331, 332, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_8 :
    m8b_16aabaa_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_9 :
    m8b_16aabaa_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_10 :
    m8b_16aabaa_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_11 :
    m8b_16aabaa_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_12 :
    m8b_16aabaa_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_13 :
    m8b_16aabaa_odBoxOk 9
      ⟨337, 338, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_14 :
    m8b_16aabaa_odBoxOk 9
      ⟨169, 170, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_15 :
    m8b_16aabaa_odBoxOk 9
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_16 :
    m8b_16aabaa_odBoxOk 9
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_17 :
    m8b_16aabaa_odBoxOk 9
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_18 :
    m8b_16aabaa_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_19 :
    m8b_16aabaa_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_20 :
    m8b_16aabaa_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_21 :
    m8b_16aabaa_odBoxOk 9
      ⟨88, 89, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_22 :
    m8b_16aabaa_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_23 :
    m8b_16aabaa_odBoxOk 9
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_24 :
    m8b_16aabaa_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_25 :
    m8b_16aabaa_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_26 :
    m8b_16aabaa_odBoxOk 9
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_27 :
    m8b_16aabaa_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_28 :
    m8b_16aabaa_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_29 :
    m8b_16aabaa_odBoxOk 9
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_30 :
    m8b_16aabaa_odBoxOk 9
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_31 :
    m8b_16aabaa_odBoxOk 9
      ⟨49, 50, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_32 :
    m8b_16aabaa_odBoxOk 9
      ⟨50, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_33 :
    m8b_16aabaa_odBoxOk 9
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_34 :
    m8b_16aabaa_odBoxOk 9
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_35 :
    m8b_16aabaa_odBoxOk 9
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_36 :
    m8b_16aabaa_odBoxOk 9
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_37 :
    m8b_16aabaa_odBoxOk 9
      ⟨55, 56, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_38 :
    m8b_16aabaa_odBoxOk 9
      ⟨56, 57, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_39 :
    m8b_16aabaa_odBoxOk 9
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_40 :
    m8b_16aabaa_odBoxOk 9
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_41 :
    m8b_16aabaa_odBoxOk 9
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_42 :
    m8b_16aabaa_odBoxOk 9
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_43 :
    m8b_16aabaa_odBoxOk 9
      ⟨61, 63, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_44 :
    m8b_16aabaa_odBoxOk 9
      ⟨63, 65, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_45 :
    m8b_16aabaa_odBoxOk 9
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_46 :
    m8b_16aabaa_odBoxOk 9
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_47 :
    m8b_16aabaa_odBoxOk 9
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_48 :
    m8b_16aabaa_odBoxOk 9
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_49 :
    m8b_16aabaa_odBoxOk 9
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_50 :
    m8b_16aabaa_odBoxOk 9
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_51 :
    m8b_16aabaa_odBoxOk 9
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_52 :
    m8b_16aabaa_odBoxOk 9
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_53 :
    m8b_16aabaa_odBoxOk 9
      ⟨81, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_54 :
    m8b_16aabaa_odBoxOk 9
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_55 :
    m8b_16aabaa_odBoxOk 9
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_56 :
    m8b_16aabaa_odBoxOk 9
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_57 :
    m8b_16aabaa_odBoxOk 9
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_58 :
    m8b_16aabaa_odBoxOk 9
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_59 :
    m8b_16aabaa_odBoxOk 9
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_60 :
    m8b_16aabaa_odBoxOk 9
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_61 :
    m8b_16aabaa_odBoxOk 9
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_62 :
    m8b_16aabaa_odBoxOk 9
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_63 :
    m8b_16aabaa_odBoxOk 9
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_64 :
    m8b_16aabaa_odBoxOk 9
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_65 :
    m8b_16aabaa_odBoxOk 9
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_66 :
    m8b_16aabaa_odBoxOk 9
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_67 :
    m8b_16aabaa_odBoxOk 9
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_68 :
    m8b_16aabaa_odBoxOk 9
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_69 :
    m8b_16aabaa_odBoxOk 9
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_70 :
    m8b_16aabaa_odBoxOk 9
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od9_71 :
    m8b_16aabaa_odBoxOk 9
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8b_16aabaa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 9
      48 1 10 1 m8b_16aabaa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od9_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
