/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Odd Chunk 11 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_od11_0 :
    m7bbsl_00a_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_1 :
    m7bbsl_00a_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_2 :
    m7bbsl_00a_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_3 :
    m7bbsl_00a_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_4 :
    m7bbsl_00a_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_5 :
    m7bbsl_00a_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_6 :
    m7bbsl_00a_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_7 :
    m7bbsl_00a_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_8 :
    m7bbsl_00a_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_9 :
    m7bbsl_00a_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_10 :
    m7bbsl_00a_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_11 :
    m7bbsl_00a_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_12 :
    m7bbsl_00a_odBoxOk 11
      ⟨54, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_13 :
    m7bbsl_00a_odBoxOk 11
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_14 :
    m7bbsl_00a_odBoxOk 11
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_15 :
    m7bbsl_00a_odBoxOk 11
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_16 :
    m7bbsl_00a_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_17 :
    m7bbsl_00a_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_18 :
    m7bbsl_00a_odBoxOk 11
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_19 :
    m7bbsl_00a_odBoxOk 11
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_20 :
    m7bbsl_00a_odBoxOk 11
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_21 :
    m7bbsl_00a_odBoxOk 11
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_22 :
    m7bbsl_00a_odBoxOk 11
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_23 :
    m7bbsl_00a_odBoxOk 11
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_24 :
    m7bbsl_00a_odBoxOk 11
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_25 :
    m7bbsl_00a_odBoxOk 11
      ⟨67, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_26 :
    m7bbsl_00a_odBoxOk 11
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_27 :
    m7bbsl_00a_odBoxOk 11
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_28 :
    m7bbsl_00a_odBoxOk 11
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_29 :
    m7bbsl_00a_odBoxOk 11
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_30 :
    m7bbsl_00a_odBoxOk 11
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_31 :
    m7bbsl_00a_odBoxOk 11
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_32 :
    m7bbsl_00a_odBoxOk 11
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_33 :
    m7bbsl_00a_odBoxOk 11
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_34 :
    m7bbsl_00a_odBoxOk 11
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_35 :
    m7bbsl_00a_odBoxOk 11
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_36 :
    m7bbsl_00a_odBoxOk 11
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_37 :
    m7bbsl_00a_odBoxOk 11
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_38 :
    m7bbsl_00a_odBoxOk 11
      ⟨93, 97, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_39 :
    m7bbsl_00a_odBoxOk 11
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_40 :
    m7bbsl_00a_odBoxOk 11
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_41 :
    m7bbsl_00a_odBoxOk 11
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_42 :
    m7bbsl_00a_odBoxOk 11
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_43 :
    m7bbsl_00a_odBoxOk 11
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_44 :
    m7bbsl_00a_odBoxOk 11
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_45 :
    m7bbsl_00a_odBoxOk 11
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_46 :
    m7bbsl_00a_odBoxOk 11
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_47 :
    m7bbsl_00a_odBoxOk 11
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_48 :
    m7bbsl_00a_odBoxOk 11
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_49 :
    m7bbsl_00a_odBoxOk 11
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_50 :
    m7bbsl_00a_odBoxOk 11
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_51 :
    m7bbsl_00a_odBoxOk 11
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_52 :
    m7bbsl_00a_odBoxOk 11
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_53 :
    m7bbsl_00a_odBoxOk 11
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_54 :
    m7bbsl_00a_odBoxOk 11
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od11_55 :
    m7bbsl_00a_odBoxOk 11
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 11
      48 1 12 1 m7bbsl_00a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od11_55 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7bbsl_00a_od12_0 :
    m7bbsl_00a_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_1 :
    m7bbsl_00a_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_2 :
    m7bbsl_00a_odBoxOk 12
      ⟨54, 55, 4, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_3 :
    m7bbsl_00a_odBoxOk 12
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_4 :
    m7bbsl_00a_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_5 :
    m7bbsl_00a_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_6 :
    m7bbsl_00a_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_7 :
    m7bbsl_00a_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_8 :
    m7bbsl_00a_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_9 :
    m7bbsl_00a_odBoxOk 12
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_10 :
    m7bbsl_00a_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_11 :
    m7bbsl_00a_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_12 :
    m7bbsl_00a_odBoxOk 12
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_13 :
    m7bbsl_00a_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_14 :
    m7bbsl_00a_odBoxOk 12
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_15 :
    m7bbsl_00a_odBoxOk 12
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_16 :
    m7bbsl_00a_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_17 :
    m7bbsl_00a_odBoxOk 12
      ⟨35, 36, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_18 :
    m7bbsl_00a_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_19 :
    m7bbsl_00a_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_20 :
    m7bbsl_00a_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_21 :
    m7bbsl_00a_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_22 :
    m7bbsl_00a_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_23 :
    m7bbsl_00a_odBoxOk 12
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_24 :
    m7bbsl_00a_odBoxOk 12
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_25 :
    m7bbsl_00a_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_26 :
    m7bbsl_00a_odBoxOk 12
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_27 :
    m7bbsl_00a_odBoxOk 12
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_28 :
    m7bbsl_00a_odBoxOk 12
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_29 :
    m7bbsl_00a_odBoxOk 12
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_30 :
    m7bbsl_00a_odBoxOk 12
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_31 :
    m7bbsl_00a_odBoxOk 12
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_32 :
    m7bbsl_00a_odBoxOk 12
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_33 :
    m7bbsl_00a_odBoxOk 12
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_34 :
    m7bbsl_00a_odBoxOk 12
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_35 :
    m7bbsl_00a_odBoxOk 12
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_36 :
    m7bbsl_00a_odBoxOk 12
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_37 :
    m7bbsl_00a_odBoxOk 12
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_38 :
    m7bbsl_00a_odBoxOk 12
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_39 :
    m7bbsl_00a_odBoxOk 12
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_40 :
    m7bbsl_00a_odBoxOk 12
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_41 :
    m7bbsl_00a_odBoxOk 12
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_42 :
    m7bbsl_00a_odBoxOk 12
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_43 :
    m7bbsl_00a_odBoxOk 12
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_44 :
    m7bbsl_00a_odBoxOk 12
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_45 :
    m7bbsl_00a_odBoxOk 12
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_46 :
    m7bbsl_00a_odBoxOk 12
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_47 :
    m7bbsl_00a_odBoxOk 12
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_48 :
    m7bbsl_00a_odBoxOk 12
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_49 :
    m7bbsl_00a_odBoxOk 12
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_50 :
    m7bbsl_00a_odBoxOk 12
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_51 :
    m7bbsl_00a_odBoxOk 12
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_52 :
    m7bbsl_00a_odBoxOk 12
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_53 :
    m7bbsl_00a_odBoxOk 12
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od12_54 :
    m7bbsl_00a_odBoxOk 12
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbsl_00a_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 12
      48 1 13 1 m7bbsl_00a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od12_54 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
