/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Odd Chunk 10 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_od10_0 :
    m7bbsl_00a_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_1 :
    m7bbsl_00a_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_2 :
    m7bbsl_00a_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_3 :
    m7bbsl_00a_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_4 :
    m7bbsl_00a_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_5 :
    m7bbsl_00a_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_6 :
    m7bbsl_00a_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_7 :
    m7bbsl_00a_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_8 :
    m7bbsl_00a_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_9 :
    m7bbsl_00a_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_10 :
    m7bbsl_00a_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_11 :
    m7bbsl_00a_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_12 :
    m7bbsl_00a_odBoxOk 10
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_13 :
    m7bbsl_00a_odBoxOk 10
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_14 :
    m7bbsl_00a_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_15 :
    m7bbsl_00a_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_16 :
    m7bbsl_00a_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_17 :
    m7bbsl_00a_odBoxOk 10
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_18 :
    m7bbsl_00a_odBoxOk 10
      ⟨53, 54, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_19 :
    m7bbsl_00a_odBoxOk 10
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_20 :
    m7bbsl_00a_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_21 :
    m7bbsl_00a_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_22 :
    m7bbsl_00a_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_23 :
    m7bbsl_00a_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_24 :
    m7bbsl_00a_odBoxOk 10
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_25 :
    m7bbsl_00a_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_26 :
    m7bbsl_00a_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_27 :
    m7bbsl_00a_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_28 :
    m7bbsl_00a_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_29 :
    m7bbsl_00a_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_30 :
    m7bbsl_00a_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_31 :
    m7bbsl_00a_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_32 :
    m7bbsl_00a_odBoxOk 10
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_33 :
    m7bbsl_00a_odBoxOk 10
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_34 :
    m7bbsl_00a_odBoxOk 10
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_35 :
    m7bbsl_00a_odBoxOk 10
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_36 :
    m7bbsl_00a_odBoxOk 10
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_37 :
    m7bbsl_00a_odBoxOk 10
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_38 :
    m7bbsl_00a_odBoxOk 10
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_39 :
    m7bbsl_00a_odBoxOk 10
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_40 :
    m7bbsl_00a_odBoxOk 10
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_41 :
    m7bbsl_00a_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_42 :
    m7bbsl_00a_odBoxOk 10
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_43 :
    m7bbsl_00a_odBoxOk 10
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_44 :
    m7bbsl_00a_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_45 :
    m7bbsl_00a_odBoxOk 10
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_46 :
    m7bbsl_00a_odBoxOk 10
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_47 :
    m7bbsl_00a_odBoxOk 10
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_48 :
    m7bbsl_00a_odBoxOk 10
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_49 :
    m7bbsl_00a_odBoxOk 10
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_50 :
    m7bbsl_00a_odBoxOk 10
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_51 :
    m7bbsl_00a_odBoxOk 10
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_52 :
    m7bbsl_00a_odBoxOk 10
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_53 :
    m7bbsl_00a_odBoxOk 10
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_54 :
    m7bbsl_00a_odBoxOk 10
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_55 :
    m7bbsl_00a_odBoxOk 10
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_56 :
    m7bbsl_00a_odBoxOk 10
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_57 :
    m7bbsl_00a_odBoxOk 10
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_58 :
    m7bbsl_00a_odBoxOk 10
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_59 :
    m7bbsl_00a_odBoxOk 10
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_60 :
    m7bbsl_00a_odBoxOk 10
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_61 :
    m7bbsl_00a_odBoxOk 10
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_62 :
    m7bbsl_00a_odBoxOk 10
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_63 :
    m7bbsl_00a_odBoxOk 10
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_64 :
    m7bbsl_00a_odBoxOk 10
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_65 :
    m7bbsl_00a_odBoxOk 10
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_66 :
    m7bbsl_00a_odBoxOk 10
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_67 :
    m7bbsl_00a_odBoxOk 10
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_68 :
    m7bbsl_00a_odBoxOk 10
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_69 :
    m7bbsl_00a_odBoxOk 10
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_70 :
    m7bbsl_00a_odBoxOk 10
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_71 :
    m7bbsl_00a_odBoxOk 10
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_72 :
    m7bbsl_00a_odBoxOk 10
      ⟨177, 185, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od10_73 :
    m7bbsl_00a_odBoxOk 10
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 10
      48 1 11 1 m7bbsl_00a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od10_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
