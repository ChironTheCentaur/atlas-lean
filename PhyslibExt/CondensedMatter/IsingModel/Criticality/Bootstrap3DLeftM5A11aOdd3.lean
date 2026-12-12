/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A11aCore

/-!
# Mixed Odd Chunk 3 for `[0.5105,0.512]x[1.17,1.175]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..6]` for `m5a_11a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_11a_od4_0 :
    m5a_11a_odBoxOk 4
      ⟨40, 41, 8, 35, 8, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_1 :
    m5a_11a_odBoxOk 4
      ⟨41, 42, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_2 :
    m5a_11a_odBoxOk 4
      ⟨42, 43, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_3 :
    m5a_11a_odBoxOk 4
      ⟨43, 44, 8, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_4 :
    m5a_11a_odBoxOk 4
      ⟨88, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_5 :
    m5a_11a_odBoxOk 4
      ⟨89, 90, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_6 :
    m5a_11a_odBoxOk 4
      ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_7 :
    m5a_11a_odBoxOk 4
      ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_8 :
    m5a_11a_odBoxOk 4
      ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_9 :
    m5a_11a_odBoxOk 4
      ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_10 :
    m5a_11a_odBoxOk 4
      ⟨94, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_11 :
    m5a_11a_odBoxOk 4
      ⟨95, 96, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_12 :
    m5a_11a_odBoxOk 4
      ⟨48, 49, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_13 :
    m5a_11a_odBoxOk 4
      ⟨49, 50, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_14 :
    m5a_11a_odBoxOk 4
      ⟨50, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_15 :
    m5a_11a_odBoxOk 4
      ⟨51, 52, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_16 :
    m5a_11a_odBoxOk 4
      ⟨52, 53, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_17 :
    m5a_11a_odBoxOk 4
      ⟨53, 55, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_18 :
    m5a_11a_odBoxOk 4
      ⟨55, 57, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_19 :
    m5a_11a_odBoxOk 4
      ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_20 :
    m5a_11a_odBoxOk 4
      ⟨59, 61, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_21 :
    m5a_11a_odBoxOk 4
      ⟨61, 63, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_22 :
    m5a_11a_odBoxOk 4
      ⟨63, 65, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_23 :
    m5a_11a_odBoxOk 4
      ⟨65, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_24 :
    m5a_11a_odBoxOk 4
      ⟨69, 73, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_25 :
    m5a_11a_odBoxOk 4
      ⟨73, 77, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_26 :
    m5a_11a_odBoxOk 4
      ⟨77, 81, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_27 :
    m5a_11a_odBoxOk 4
      ⟨81, 85, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_28 :
    m5a_11a_odBoxOk 4
      ⟨85, 89, 8, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_29 :
    m5a_11a_odBoxOk 4
      ⟨89, 93, 8, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_30 :
    m5a_11a_odBoxOk 4
      ⟨93, 101, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_31 :
    m5a_11a_odBoxOk 4
      ⟨101, 109, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_32 :
    m5a_11a_odBoxOk 4
      ⟨109, 117, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_33 :
    m5a_11a_odBoxOk 4
      ⟨117, 125, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_34 :
    m5a_11a_odBoxOk 4
      ⟨125, 133, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_35 :
    m5a_11a_odBoxOk 4
      ⟨133, 141, 8, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_36 :
    m5a_11a_odBoxOk 4
      ⟨141, 149, 8, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_37 :
    m5a_11a_odBoxOk 4
      ⟨149, 157, 8, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_38 :
    m5a_11a_odBoxOk 4
      ⟨157, 173, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_39 :
    m5a_11a_odBoxOk 4
      ⟨173, 189, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_40 :
    m5a_11a_odBoxOk 4
      ⟨189, 205, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_41 :
    m5a_11a_odBoxOk 4
      ⟨205, 221, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_42 :
    m5a_11a_odBoxOk 4
      ⟨221, 237, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_43 :
    m5a_11a_odBoxOk 4
      ⟨237, 253, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_44 :
    m5a_11a_odBoxOk 4
      ⟨253, 269, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_45 :
    m5a_11a_odBoxOk 4
      ⟨269, 285, 8, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_46 :
    m5a_11a_odBoxOk 4
      ⟨285, 301, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od4_47 :
    m5a_11a_odBoxOk 4
      ⟨301, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_11a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11a_pPos m5a_11a_pNeg m5a_11a_pPosCol m5a_11a_pNegCol
      1021 1024 2340 2350 2000 4
      40 1 5 1 m5a_11a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od4_47 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_11a_od5_0 :
    m5a_11a_odBoxOk 5
      ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_1 :
    m5a_11a_odBoxOk 5
      ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_2 :
    m5a_11a_odBoxOk 5
      ⟨50, 51, 8, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_3 :
    m5a_11a_odBoxOk 5
      ⟨102, 103, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_4 :
    m5a_11a_odBoxOk 5
      ⟨103, 104, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_5 :
    m5a_11a_odBoxOk 5
      ⟨104, 105, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_6 :
    m5a_11a_odBoxOk 5
      ⟨105, 106, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_7 :
    m5a_11a_odBoxOk 5
      ⟨106, 107, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_8 :
    m5a_11a_odBoxOk 5
      ⟨107, 108, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_9 :
    m5a_11a_odBoxOk 5
      ⟨54, 55, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_10 :
    m5a_11a_odBoxOk 5
      ⟨55, 56, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_11 :
    m5a_11a_odBoxOk 5
      ⟨56, 57, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_12 :
    m5a_11a_odBoxOk 5
      ⟨57, 58, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_13 :
    m5a_11a_odBoxOk 5
      ⟨29, 30, 4, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_14 :
    m5a_11a_odBoxOk 5
      ⟨30, 31, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_15 :
    m5a_11a_odBoxOk 5
      ⟨31, 32, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_16 :
    m5a_11a_odBoxOk 5
      ⟨32, 33, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_17 :
    m5a_11a_odBoxOk 5
      ⟨33, 34, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_18 :
    m5a_11a_odBoxOk 5
      ⟨34, 35, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_19 :
    m5a_11a_odBoxOk 5
      ⟨35, 36, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_20 :
    m5a_11a_odBoxOk 5
      ⟨36, 37, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_21 :
    m5a_11a_odBoxOk 5
      ⟨37, 39, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_22 :
    m5a_11a_odBoxOk 5
      ⟨39, 41, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_23 :
    m5a_11a_odBoxOk 5
      ⟨41, 43, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_24 :
    m5a_11a_odBoxOk 5
      ⟨43, 45, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_25 :
    m5a_11a_odBoxOk 5
      ⟨45, 47, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_26 :
    m5a_11a_odBoxOk 5
      ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_27 :
    m5a_11a_odBoxOk 5
      ⟨49, 53, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_28 :
    m5a_11a_odBoxOk 5
      ⟨53, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_29 :
    m5a_11a_odBoxOk 5
      ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_30 :
    m5a_11a_odBoxOk 5
      ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_31 :
    m5a_11a_odBoxOk 5
      ⟨65, 69, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_32 :
    m5a_11a_odBoxOk 5
      ⟨69, 73, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_33 :
    m5a_11a_odBoxOk 5
      ⟨73, 81, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_34 :
    m5a_11a_odBoxOk 5
      ⟨81, 89, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_35 :
    m5a_11a_odBoxOk 5
      ⟨89, 97, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_36 :
    m5a_11a_odBoxOk 5
      ⟨97, 105, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_37 :
    m5a_11a_odBoxOk 5
      ⟨105, 113, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_38 :
    m5a_11a_odBoxOk 5
      ⟨113, 121, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_39 :
    m5a_11a_odBoxOk 5
      ⟨121, 137, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_40 :
    m5a_11a_odBoxOk 5
      ⟨137, 153, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od5_41 :
    m5a_11a_odBoxOk 5
      ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_11a_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11a_pPos m5a_11a_pNeg m5a_11a_pPosCol m5a_11a_pNegCol
      1021 1024 2340 2350 2000 5
      40 1 6 1 m5a_11a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od5_41 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_11a_od6_0 :
    m5a_11a_odBoxOk 6
      ⟨56, 57, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_1 :
    m5a_11a_odBoxOk 6
      ⟨114, 115, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_2 :
    m5a_11a_odBoxOk 6
      ⟨115, 116, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_3 :
    m5a_11a_odBoxOk 6
      ⟨116, 117, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_4 :
    m5a_11a_odBoxOk 6
      ⟨117, 118, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_5 :
    m5a_11a_odBoxOk 6
      ⟨118, 119, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_6 :
    m5a_11a_odBoxOk 6
      ⟨119, 120, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_7 :
    m5a_11a_odBoxOk 6
      ⟨120, 121, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_8 :
    m5a_11a_odBoxOk 6
      ⟨121, 123, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_9 :
    m5a_11a_odBoxOk 6
      ⟨123, 125, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_10 :
    m5a_11a_odBoxOk 6
      ⟨125, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_11 :
    m5a_11a_odBoxOk 6
      ⟨127, 131, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_12 :
    m5a_11a_odBoxOk 6
      ⟨131, 135, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_13 :
    m5a_11a_odBoxOk 6
      ⟨135, 139, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_14 :
    m5a_11a_odBoxOk 6
      ⟨139, 143, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_15 :
    m5a_11a_odBoxOk 6
      ⟨143, 147, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_16 :
    m5a_11a_odBoxOk 6
      ⟨147, 155, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_17 :
    m5a_11a_odBoxOk 6
      ⟨155, 163, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_18 :
    m5a_11a_odBoxOk 6
      ⟨163, 171, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_19 :
    m5a_11a_odBoxOk 6
      ⟨171, 179, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_20 :
    m5a_11a_odBoxOk 6
      ⟨179, 187, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_21 :
    m5a_11a_odBoxOk 6
      ⟨187, 195, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_22 :
    m5a_11a_odBoxOk 6
      ⟨195, 203, 16, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_23 :
    m5a_11a_odBoxOk 6
      ⟨203, 219, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_24 :
    m5a_11a_odBoxOk 6
      ⟨219, 235, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_25 :
    m5a_11a_odBoxOk 6
      ⟨235, 251, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_26 :
    m5a_11a_odBoxOk 6
      ⟨251, 267, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_27 :
    m5a_11a_odBoxOk 6
      ⟨267, 283, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_28 :
    m5a_11a_odBoxOk 6
      ⟨283, 299, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_29 :
    m5a_11a_odBoxOk 6
      ⟨299, 315, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_30 :
    m5a_11a_odBoxOk 6
      ⟨315, 331, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_31 :
    m5a_11a_odBoxOk 6
      ⟨331, 363, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_32 :
    m5a_11a_odBoxOk 6
      ⟨363, 395, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_33 :
    m5a_11a_odBoxOk 6
      ⟨395, 427, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_34 :
    m5a_11a_odBoxOk 6
      ⟨427, 459, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_35 :
    m5a_11a_odBoxOk 6
      ⟨459, 491, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_36 :
    m5a_11a_odBoxOk 6
      ⟨491, 523, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_37 :
    m5a_11a_odBoxOk 6
      ⟨523, 555, 16, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_38 :
    m5a_11a_odBoxOk 6
      ⟨555, 587, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_11a_od6_39 :
    m5a_11a_odBoxOk 6
      ⟨587, 640, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_11a_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11a_pPos m5a_11a_pNeg m5a_11a_pPosCol m5a_11a_pNegCol
      1021 1024 2340 2350 2000 6
      40 1 7 1 m5a_11a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_11a_od6_39 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
