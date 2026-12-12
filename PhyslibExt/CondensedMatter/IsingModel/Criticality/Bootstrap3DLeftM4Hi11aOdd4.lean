/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi11aCore

/-!
# Mixed Odd Chunk 4 for `[0.5085,0.509]x[1.2625,1.26625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..11]` for `m4hi_11a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_11a_od6_0 :
    m4hi_11a_odBoxOk 6
      ⟨56, 57, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_1 :
    m4hi_11a_odBoxOk 6
      ⟨57, 58, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_2 :
    m4hi_11a_odBoxOk 6
      ⟨116, 117, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_3 :
    m4hi_11a_odBoxOk 6
      ⟨117, 118, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_4 :
    m4hi_11a_odBoxOk 6
      ⟨236, 237, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_5 :
    m4hi_11a_odBoxOk 6
      ⟨237, 238, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_6 :
    m4hi_11a_odBoxOk 6
      ⟨238, 239, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_7 :
    m4hi_11a_odBoxOk 6
      ⟨239, 240, 32, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_8 :
    m4hi_11a_odBoxOk 6
      ⟨120, 121, 16, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_9 :
    m4hi_11a_odBoxOk 6
      ⟨121, 122, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_10 :
    m4hi_11a_odBoxOk 6
      ⟨61, 62, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_11 :
    m4hi_11a_odBoxOk 6
      ⟨62, 63, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_12 :
    m4hi_11a_odBoxOk 6
      ⟨63, 64, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_13 :
    m4hi_11a_odBoxOk 6
      ⟨32, 33, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_14 :
    m4hi_11a_odBoxOk 6
      ⟨33, 34, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_15 :
    m4hi_11a_odBoxOk 6
      ⟨34, 35, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_16 :
    m4hi_11a_odBoxOk 6
      ⟨35, 36, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_17 :
    m4hi_11a_odBoxOk 6
      ⟨36, 37, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_18 :
    m4hi_11a_odBoxOk 6
      ⟨37, 39, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_19 :
    m4hi_11a_odBoxOk 6
      ⟨39, 41, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_20 :
    m4hi_11a_odBoxOk 6
      ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_21 :
    m4hi_11a_odBoxOk 6
      ⟨43, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_22 :
    m4hi_11a_odBoxOk 6
      ⟨45, 47, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_23 :
    m4hi_11a_odBoxOk 6
      ⟨47, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_24 :
    m4hi_11a_odBoxOk 6
      ⟨49, 51, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_25 :
    m4hi_11a_odBoxOk 6
      ⟨51, 55, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_26 :
    m4hi_11a_odBoxOk 6
      ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_27 :
    m4hi_11a_odBoxOk 6
      ⟨59, 63, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_28 :
    m4hi_11a_odBoxOk 6
      ⟨63, 67, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_29 :
    m4hi_11a_odBoxOk 6
      ⟨67, 71, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_30 :
    m4hi_11a_odBoxOk 6
      ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_31 :
    m4hi_11a_odBoxOk 6
      ⟨75, 79, 4, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_32 :
    m4hi_11a_odBoxOk 6
      ⟨79, 83, 4, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_33 :
    m4hi_11a_odBoxOk 6
      ⟨83, 87, 4, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_34 :
    m4hi_11a_odBoxOk 6
      ⟨87, 95, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_35 :
    m4hi_11a_odBoxOk 6
      ⟨95, 103, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_36 :
    m4hi_11a_odBoxOk 6
      ⟨103, 111, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_37 :
    m4hi_11a_odBoxOk 6
      ⟨111, 119, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_38 :
    m4hi_11a_odBoxOk 6
      ⟨119, 127, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_39 :
    m4hi_11a_odBoxOk 6
      ⟨127, 135, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_40 :
    m4hi_11a_odBoxOk 6
      ⟨135, 143, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_41 :
    m4hi_11a_odBoxOk 6
      ⟨143, 151, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od6_42 :
    m4hi_11a_odBoxOk 6
      ⟨151, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11a_od6_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_pPos m4hi_11a_pNeg m4hi_11a_pPosCol m4hi_11a_pNegCol
      2034 2036 5050 5065 4000 6
      40 1 7 1 m4hi_11a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od6_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11a_od7_0 :
    m4hi_11a_odBoxOk 7
      ⟨32, 33, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_1 :
    m4hi_11a_odBoxOk 7
      ⟨33, 34, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_2 :
    m4hi_11a_odBoxOk 7
      ⟨68, 69, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_3 :
    m4hi_11a_odBoxOk 7
      ⟨69, 71, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_4 :
    m4hi_11a_odBoxOk 7
      ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_5 :
    m4hi_11a_odBoxOk 7
      ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_6 :
    m4hi_11a_odBoxOk 7
      ⟨75, 77, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_7 :
    m4hi_11a_odBoxOk 7
      ⟨77, 81, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_8 :
    m4hi_11a_odBoxOk 7
      ⟨81, 85, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_9 :
    m4hi_11a_odBoxOk 7
      ⟨85, 89, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_10 :
    m4hi_11a_odBoxOk 7
      ⟨89, 93, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_11 :
    m4hi_11a_odBoxOk 7
      ⟨93, 97, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_12 :
    m4hi_11a_odBoxOk 7
      ⟨97, 105, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_13 :
    m4hi_11a_odBoxOk 7
      ⟨105, 113, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_14 :
    m4hi_11a_odBoxOk 7
      ⟨113, 121, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_15 :
    m4hi_11a_odBoxOk 7
      ⟨121, 129, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_16 :
    m4hi_11a_odBoxOk 7
      ⟨129, 137, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_17 :
    m4hi_11a_odBoxOk 7
      ⟨137, 153, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_18 :
    m4hi_11a_odBoxOk 7
      ⟨153, 169, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_19 :
    m4hi_11a_odBoxOk 7
      ⟨169, 185, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_20 :
    m4hi_11a_odBoxOk 7
      ⟨185, 201, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_21 :
    m4hi_11a_odBoxOk 7
      ⟨201, 217, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_22 :
    m4hi_11a_odBoxOk 7
      ⟨217, 233, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_23 :
    m4hi_11a_odBoxOk 7
      ⟨233, 265, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_24 :
    m4hi_11a_odBoxOk 7
      ⟨265, 297, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od7_25 :
    m4hi_11a_odBoxOk 7
      ⟨297, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11a_od7_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_pPos m4hi_11a_pNeg m4hi_11a_pPosCol m4hi_11a_pNegCol
      2034 2036 5050 5065 4000 7
      40 1 8 1 m4hi_11a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od7_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11a_od8_0 :
    m4hi_11a_odBoxOk 8
      ⟨72, 73, 8, 31, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_1 :
    m4hi_11a_odBoxOk 8
      ⟨73, 74, 8, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_2 :
    m4hi_11a_odBoxOk 8
      ⟨74, 75, 8, 31, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_3 :
    m4hi_11a_odBoxOk 8
      ⟨150, 151, 16, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_4 :
    m4hi_11a_odBoxOk 8
      ⟨151, 153, 16, 31, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_5 :
    m4hi_11a_odBoxOk 8
      ⟨153, 155, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_6 :
    m4hi_11a_odBoxOk 8
      ⟨155, 157, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_7 :
    m4hi_11a_odBoxOk 8
      ⟨157, 161, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_8 :
    m4hi_11a_odBoxOk 8
      ⟨161, 165, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_9 :
    m4hi_11a_odBoxOk 8
      ⟨165, 169, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_10 :
    m4hi_11a_odBoxOk 8
      ⟨169, 173, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_11 :
    m4hi_11a_odBoxOk 8
      ⟨173, 181, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_12 :
    m4hi_11a_odBoxOk 8
      ⟨181, 189, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_13 :
    m4hi_11a_odBoxOk 8
      ⟨189, 197, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_14 :
    m4hi_11a_odBoxOk 8
      ⟨197, 205, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_15 :
    m4hi_11a_odBoxOk 8
      ⟨205, 213, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_16 :
    m4hi_11a_odBoxOk 8
      ⟨213, 221, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_17 :
    m4hi_11a_odBoxOk 8
      ⟨221, 237, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_18 :
    m4hi_11a_odBoxOk 8
      ⟨237, 253, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_19 :
    m4hi_11a_odBoxOk 8
      ⟨253, 269, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_20 :
    m4hi_11a_odBoxOk 8
      ⟨269, 285, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_21 :
    m4hi_11a_odBoxOk 8
      ⟨285, 301, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_22 :
    m4hi_11a_odBoxOk 8
      ⟨301, 317, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_23 :
    m4hi_11a_odBoxOk 8
      ⟨317, 333, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_24 :
    m4hi_11a_odBoxOk 8
      ⟨333, 349, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_25 :
    m4hi_11a_odBoxOk 8
      ⟨349, 381, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_26 :
    m4hi_11a_odBoxOk 8
      ⟨381, 413, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_27 :
    m4hi_11a_odBoxOk 8
      ⟨413, 445, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_28 :
    m4hi_11a_odBoxOk 8
      ⟨445, 477, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_29 :
    m4hi_11a_odBoxOk 8
      ⟨477, 509, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_30 :
    m4hi_11a_odBoxOk 8
      ⟨509, 541, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_31 :
    m4hi_11a_odBoxOk 8
      ⟨541, 573, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_32 :
    m4hi_11a_odBoxOk 8
      ⟨573, 605, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od8_33 :
    m4hi_11a_odBoxOk 8
      ⟨605, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11a_od8_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_pPos m4hi_11a_pNeg m4hi_11a_pPosCol m4hi_11a_pNegCol
      2034 2036 5050 5065 4000 8
      40 1 9 1 m4hi_11a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od8_33 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11a_od9_0 :
    m4hi_11a_odBoxOk 9
      ⟨40, 41, 4, 30, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_1 :
    m4hi_11a_odBoxOk 9
      ⟨41, 42, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_2 :
    m4hi_11a_odBoxOk 9
      ⟨42, 43, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_3 :
    m4hi_11a_odBoxOk 9
      ⟨43, 44, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_4 :
    m4hi_11a_odBoxOk 9
      ⟨44, 45, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_5 :
    m4hi_11a_odBoxOk 9
      ⟨45, 47, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_6 :
    m4hi_11a_odBoxOk 9
      ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_7 :
    m4hi_11a_odBoxOk 9
      ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_8 :
    m4hi_11a_odBoxOk 9
      ⟨51, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_9 :
    m4hi_11a_odBoxOk 9
      ⟨53, 57, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_10 :
    m4hi_11a_odBoxOk 9
      ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_11 :
    m4hi_11a_odBoxOk 9
      ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_12 :
    m4hi_11a_odBoxOk 9
      ⟨65, 69, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_13 :
    m4hi_11a_odBoxOk 9
      ⟨69, 77, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_14 :
    m4hi_11a_odBoxOk 9
      ⟨77, 85, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_15 :
    m4hi_11a_odBoxOk 9
      ⟨85, 93, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_16 :
    m4hi_11a_odBoxOk 9
      ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_17 :
    m4hi_11a_odBoxOk 9
      ⟨101, 109, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_18 :
    m4hi_11a_odBoxOk 9
      ⟨109, 117, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_19 :
    m4hi_11a_odBoxOk 9
      ⟨117, 133, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_20 :
    m4hi_11a_odBoxOk 9
      ⟨133, 149, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od9_21 :
    m4hi_11a_odBoxOk 9
      ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11a_od9_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_pPos m4hi_11a_pNeg m4hi_11a_pPosCol m4hi_11a_pNegCol
      2034 2036 5050 5065 4000 9
      40 1 10 1 m4hi_11a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od9_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11a_od10_0 :
    m4hi_11a_odBoxOk 10
      ⟨44, 45, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_1 :
    m4hi_11a_odBoxOk 10
      ⟨45, 46, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_2 :
    m4hi_11a_odBoxOk 10
      ⟨46, 47, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_3 :
    m4hi_11a_odBoxOk 10
      ⟨47, 48, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_4 :
    m4hi_11a_odBoxOk 10
      ⟨48, 49, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_5 :
    m4hi_11a_odBoxOk 10
      ⟨49, 50, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_6 :
    m4hi_11a_odBoxOk 10
      ⟨25, 26, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_7 :
    m4hi_11a_odBoxOk 10
      ⟨26, 27, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_8 :
    m4hi_11a_odBoxOk 10
      ⟨27, 28, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_9 :
    m4hi_11a_odBoxOk 10
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_10 :
    m4hi_11a_odBoxOk 10
      ⟨29, 30, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_11 :
    m4hi_11a_odBoxOk 10
      ⟨15, 16, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_12 :
    m4hi_11a_odBoxOk 10
      ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_13 :
    m4hi_11a_odBoxOk 10
      ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_14 :
    m4hi_11a_odBoxOk 10
      ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_15 :
    m4hi_11a_odBoxOk 10
      ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_16 :
    m4hi_11a_odBoxOk 10
      ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_17 :
    m4hi_11a_odBoxOk 10
      ⟨21, 22, 1, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_18 :
    m4hi_11a_odBoxOk 10
      ⟨22, 24, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_19 :
    m4hi_11a_odBoxOk 10
      ⟨24, 26, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_20 :
    m4hi_11a_odBoxOk 10
      ⟨26, 28, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_21 :
    m4hi_11a_odBoxOk 10
      ⟨28, 30, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_22 :
    m4hi_11a_odBoxOk 10
      ⟨30, 32, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_23 :
    m4hi_11a_odBoxOk 10
      ⟨32, 34, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_24 :
    m4hi_11a_odBoxOk 10
      ⟨34, 36, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_25 :
    m4hi_11a_odBoxOk 10
      ⟨36, 38, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od10_26 :
    m4hi_11a_odBoxOk 10
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11a_od10_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_pPos m4hi_11a_pNeg m4hi_11a_pPosCol m4hi_11a_pNegCol
      2034 2036 5050 5065 4000 10
      40 1 11 1 m4hi_11a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od10_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_11a_od11_0 :
    m4hi_11a_odBoxOk 11
      ⟨48, 49, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_1 :
    m4hi_11a_odBoxOk 11
      ⟨49, 50, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_2 :
    m4hi_11a_odBoxOk 11
      ⟨50, 51, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_3 :
    m4hi_11a_odBoxOk 11
      ⟨51, 52, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_4 :
    m4hi_11a_odBoxOk 11
      ⟨26, 27, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_5 :
    m4hi_11a_odBoxOk 11
      ⟨27, 28, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_6 :
    m4hi_11a_odBoxOk 11
      ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_7 :
    m4hi_11a_odBoxOk 11
      ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_8 :
    m4hi_11a_odBoxOk 11
      ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_9 :
    m4hi_11a_odBoxOk 11
      ⟨33, 35, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_10 :
    m4hi_11a_odBoxOk 11
      ⟨35, 37, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_11 :
    m4hi_11a_odBoxOk 11
      ⟨37, 41, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_12 :
    m4hi_11a_odBoxOk 11
      ⟨41, 45, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_13 :
    m4hi_11a_odBoxOk 11
      ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_14 :
    m4hi_11a_odBoxOk 11
      ⟨49, 53, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_15 :
    m4hi_11a_odBoxOk 11
      ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_16 :
    m4hi_11a_odBoxOk 11
      ⟨57, 65, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_17 :
    m4hi_11a_odBoxOk 11
      ⟨65, 73, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_11a_od11_18 :
    m4hi_11a_odBoxOk 11
      ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m4hi_11a_od11_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_11a_pPos m4hi_11a_pNeg m4hi_11a_pPosCol m4hi_11a_pNegCol
      2034 2036 5050 5065 4000 11
      40 1 12 1 m4hi_11a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_11a_od11_18 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
