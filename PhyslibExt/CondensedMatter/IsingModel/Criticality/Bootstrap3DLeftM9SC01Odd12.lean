/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC01Core

/-!
# Mixed Odd Chunk 12 for `[0.515,0.516]x[1.3775,1.378]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..18]` for `m9sc_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_01_od15_0 :
    m9sc_01_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_1 :
    m9sc_01_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_2 :
    m9sc_01_odBoxOk 15
      ⟨66, 67, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_3 :
    m9sc_01_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_4 :
    m9sc_01_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_5 :
    m9sc_01_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_6 :
    m9sc_01_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_7 :
    m9sc_01_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_8 :
    m9sc_01_odBoxOk 15
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_9 :
    m9sc_01_odBoxOk 15
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_10 :
    m9sc_01_odBoxOk 15
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_11 :
    m9sc_01_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_12 :
    m9sc_01_odBoxOk 15
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_13 :
    m9sc_01_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_14 :
    m9sc_01_odBoxOk 15
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_15 :
    m9sc_01_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_16 :
    m9sc_01_odBoxOk 15
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_17 :
    m9sc_01_odBoxOk 15
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_18 :
    m9sc_01_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_19 :
    m9sc_01_odBoxOk 15
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_20 :
    m9sc_01_odBoxOk 15
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_21 :
    m9sc_01_odBoxOk 15
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_22 :
    m9sc_01_odBoxOk 15
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_23 :
    m9sc_01_odBoxOk 15
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_24 :
    m9sc_01_odBoxOk 15
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_25 :
    m9sc_01_odBoxOk 15
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_26 :
    m9sc_01_odBoxOk 15
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_27 :
    m9sc_01_odBoxOk 15
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_28 :
    m9sc_01_odBoxOk 15
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_29 :
    m9sc_01_odBoxOk 15
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_30 :
    m9sc_01_odBoxOk 15
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_31 :
    m9sc_01_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_32 :
    m9sc_01_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_33 :
    m9sc_01_odBoxOk 15
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_34 :
    m9sc_01_odBoxOk 15
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_35 :
    m9sc_01_odBoxOk 15
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_36 :
    m9sc_01_odBoxOk 15
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_37 :
    m9sc_01_odBoxOk 15
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_38 :
    m9sc_01_odBoxOk 15
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_39 :
    m9sc_01_odBoxOk 15
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_40 :
    m9sc_01_odBoxOk 15
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_41 :
    m9sc_01_odBoxOk 15
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_42 :
    m9sc_01_odBoxOk 15
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_43 :
    m9sc_01_odBoxOk 15
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_44 :
    m9sc_01_odBoxOk 15
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od15_45 :
    m9sc_01_odBoxOk 15
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_01_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_01_pPos m9sc_01_pNeg m9sc_01_pPosCol m9sc_01_pNegCol
      1030 1032 2755 2756 2000 15
      48 1 16 1 m9sc_01_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od15_45 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sc_01_od16_0 :
    m9sc_01_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_1 :
    m9sc_01_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_2 :
    m9sc_01_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_3 :
    m9sc_01_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_4 :
    m9sc_01_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_5 :
    m9sc_01_odBoxOk 16
      ⟨73, 74, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_6 :
    m9sc_01_odBoxOk 16
      ⟨37, 38, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_7 :
    m9sc_01_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_8 :
    m9sc_01_odBoxOk 16
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_9 :
    m9sc_01_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_10 :
    m9sc_01_odBoxOk 16
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_11 :
    m9sc_01_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_12 :
    m9sc_01_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_13 :
    m9sc_01_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_14 :
    m9sc_01_odBoxOk 16
      ⟨45, 47, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_15 :
    m9sc_01_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_16 :
    m9sc_01_odBoxOk 16
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_17 :
    m9sc_01_odBoxOk 16
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_18 :
    m9sc_01_odBoxOk 16
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_19 :
    m9sc_01_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_20 :
    m9sc_01_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_21 :
    m9sc_01_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_22 :
    m9sc_01_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_23 :
    m9sc_01_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_24 :
    m9sc_01_odBoxOk 16
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_25 :
    m9sc_01_odBoxOk 16
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_26 :
    m9sc_01_odBoxOk 16
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_27 :
    m9sc_01_odBoxOk 16
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_28 :
    m9sc_01_odBoxOk 16
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_29 :
    m9sc_01_odBoxOk 16
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_30 :
    m9sc_01_odBoxOk 16
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_31 :
    m9sc_01_odBoxOk 16
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od16_32 :
    m9sc_01_odBoxOk 16
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_01_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_01_pPos m9sc_01_pNeg m9sc_01_pPosCol m9sc_01_pNegCol
      1030 1032 2755 2756 2000 16
      48 1 17 1 m9sc_01_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od16_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sc_01_od17_0 :
    m9sc_01_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_1 :
    m9sc_01_odBoxOk 17
      ⟨73, 74, 4, 30, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_2 :
    m9sc_01_odBoxOk 17
      ⟨74, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_3 :
    m9sc_01_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_4 :
    m9sc_01_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_5 :
    m9sc_01_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_6 :
    m9sc_01_odBoxOk 17
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_7 :
    m9sc_01_odBoxOk 17
      ⟨79, 80, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_8 :
    m9sc_01_odBoxOk 17
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_9 :
    m9sc_01_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_10 :
    m9sc_01_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_11 :
    m9sc_01_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_12 :
    m9sc_01_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_13 :
    m9sc_01_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_14 :
    m9sc_01_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_15 :
    m9sc_01_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_16 :
    m9sc_01_odBoxOk 17
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_17 :
    m9sc_01_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_18 :
    m9sc_01_odBoxOk 17
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_19 :
    m9sc_01_odBoxOk 17
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_20 :
    m9sc_01_odBoxOk 17
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_21 :
    m9sc_01_odBoxOk 17
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_22 :
    m9sc_01_odBoxOk 17
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_23 :
    m9sc_01_odBoxOk 17
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_24 :
    m9sc_01_odBoxOk 17
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_25 :
    m9sc_01_odBoxOk 17
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_26 :
    m9sc_01_odBoxOk 17
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_27 :
    m9sc_01_odBoxOk 17
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_28 :
    m9sc_01_odBoxOk 17
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_29 :
    m9sc_01_odBoxOk 17
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_30 :
    m9sc_01_odBoxOk 17
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_31 :
    m9sc_01_odBoxOk 17
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_32 :
    m9sc_01_odBoxOk 17
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_33 :
    m9sc_01_odBoxOk 17
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_34 :
    m9sc_01_odBoxOk 17
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_35 :
    m9sc_01_odBoxOk 17
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_36 :
    m9sc_01_odBoxOk 17
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_37 :
    m9sc_01_odBoxOk 17
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_38 :
    m9sc_01_odBoxOk 17
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_39 :
    m9sc_01_odBoxOk 17
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_40 :
    m9sc_01_odBoxOk 17
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od17_41 :
    m9sc_01_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_01_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_01_pPos m9sc_01_pNeg m9sc_01_pPosCol m9sc_01_pNegCol
      1030 1032 2755 2756 2000 17
      48 1 18 1 m9sc_01_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od17_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9sc_01_od18_0 :
    m9sc_01_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_1 :
    m9sc_01_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_2 :
    m9sc_01_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_3 :
    m9sc_01_odBoxOk 18
      ⟨79, 80, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_4 :
    m9sc_01_odBoxOk 18
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_5 :
    m9sc_01_odBoxOk 18
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_6 :
    m9sc_01_odBoxOk 18
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_7 :
    m9sc_01_odBoxOk 18
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_8 :
    m9sc_01_odBoxOk 18
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_9 :
    m9sc_01_odBoxOk 18
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_10 :
    m9sc_01_odBoxOk 18
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_11 :
    m9sc_01_odBoxOk 18
      ⟨47, 49, 2, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_12 :
    m9sc_01_odBoxOk 18
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_13 :
    m9sc_01_odBoxOk 18
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_14 :
    m9sc_01_odBoxOk 18
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_15 :
    m9sc_01_odBoxOk 18
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_16 :
    m9sc_01_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_17 :
    m9sc_01_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_18 :
    m9sc_01_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_19 :
    m9sc_01_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_20 :
    m9sc_01_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_21 :
    m9sc_01_odBoxOk 18
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_22 :
    m9sc_01_odBoxOk 18
      ⟨69, 73, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_23 :
    m9sc_01_odBoxOk 18
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_24 :
    m9sc_01_odBoxOk 18
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_25 :
    m9sc_01_odBoxOk 18
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_26 :
    m9sc_01_odBoxOk 18
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_27 :
    m9sc_01_odBoxOk 18
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_01_od18_28 :
    m9sc_01_odBoxOk 18
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sc_01_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_01_pPos m9sc_01_pNeg m9sc_01_pPosCol m9sc_01_pNegCol
      1030 1032 2755 2756 2000 18
      48 1 19 1 m9sc_01_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_01_od18_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
